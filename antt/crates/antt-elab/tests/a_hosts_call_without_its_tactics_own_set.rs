// Copyright 2026 Rattle Foundation contributors
// SPDX-License-Identifier: Apache-2.0

//! E273: a plug-in's tactic names a set of its own ([`Tactic::its_own_set`]), and a term that a host hands over calls it. The term finds the set through a line of another library or
//! through a mount. Once that leads elsewhere the call may not go on without the set, or an allowed axiom over it reads otherwise: here `Unit` with the set, and `⊥` without.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use antt_elab::build::Node;
use antt_elab::fmt::FmtScope;
use antt_elab::names::{Name, NameTable};
use antt_elab::plugin::{
    Bracket, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins, Refusal, Scope,
    Stretch, WithPlugins, use_tree_at,
};
use antt_elab::project::{Library, Mount, Project, Source};
use antt_elab::session::entry::{GuestScope, GuestUse};
use antt_elab::session::{CheckOptions, Child, ProjectModules, check_modules};
use antt_elab::span::{Handle, Span};
use antt_elab::tactic::on_values::{self as v, Class, Made, No};
use antt_elab::tactic::{Kind, Mode, Place, Runs, Shape, Tactic};

/// `first L`: the first definition in the set of this name, or else in `L`.
struct First(&'static str);

impl Tactic for First {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn its_own_set(&self) -> Option<&'static str> {
        Some(self.0)
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let entries = given.own.iter().chain(given.list.iter().flatten());
        let mut names = entries.flat_map(|e| match &e.is {
            v::Is::Name(names) => &names[..],
            _ => &[],
        });
        match names.find_map(|it| tc.definition(it)) {
            Some((first, _)) => Ok(Made::of(tc.def(first, &[]))),
            None => Err(No::new(
                Kind::TacticRefused,
                Class::NothingFound,
                "no definition",
                tc.at,
            )),
        }
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::List],
            mode: Mode::Check,
            shown: "L",
        }]
    }
    fn summary(&self) -> &'static str {
        "the first definition"
    }
}

/// The host: a plug-in whose module `Host.T` has the tactic [`First`], and whose module `Host.A` it fills with an axiom `a` of the type `ty`, a term that is read with `leaves`.
struct Host {
    set: &'static str,
    ty: &'static str,
    leaves: Vec<GuestUse>,
}

impl Plugin for Host {
    fn root(&self) -> &str {
        "Host"
    }
    fn describe(&self) -> String {
        "a plug-in whose tactic names a set".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["Host.A", "Host.T"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = match name {
            "Host.T" => BuiltModule::default(),
            "Host.A" => BuiltModule {
                stretches: vec![Stretch::at_the_margin(self.ty, Handle(0))],
                reads: self.leaves.clone(),
                ..BuiltModule::default()
            },
            _ => return Err(format!("no module {name}")),
        };
        let identity = format!("{:?}", built.reads);
        Ok(PluginModule::new(Some(built), Vec::new(), identity))
    }
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
        let first = || NamedTactic {
            name: "first".into(),
            code: Arc::new(First(self.set)),
        };
        Vec::from_iter((name == "Host.T").then(first))
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        if name == "Host.A" {
            let scope = GuestScope {
                uses: self.leaves.clone(),
                ..Default::default()
            };
            let (mut g, at) = (m.builder().group(&[], &[]), m.stretch(0));
            let ty = m.term(&mut names, &mut g, at, &scope)?;
            let place = names.place(Handle(1));
            let a = names.given(&Name::read("a").expect("a name"), "the host", place)?;
            m.submit(&names, &g.axiom(a, ty)?);
        }
        Ok(())
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
}

/// The libraries, each with its dependencies.
const LIBRARIES: [(&str, &[usize]); 5] = [
    ("top", &[4]),
    ("Far", &[]),
    ("Other", &[]),
    ("Mid", &[1, 2]),
    ("Host", &[1, 2, 3]),
];
const FAR: usize = 1;
const OTHER: usize = 2;
const MID: usize = 3;
const HOST: usize = 4;

/// A case: the set that [`First`] names, the type of the host's axiom, the leaves with which that term comes, the line that `Mid` begins with, and which library is mounted where, and for whom.
#[derive(Clone, Copy, Debug)]
struct Case {
    set: &'static str,
    ty: &'static str,
    leaves: &'static [&'static str],
    line: &'static str,
    mounts: &'static [(usize, usize, &'static str)],
}

/// `Unit` with the set of [`First`], and `⊥` without.
const CALL: &str = "let t : Type 0 = first V in t";
const SET: &str = "Far.S.set";
const BY_A_LINE: &[&str] = &["Mid.Far", "Mid.{V}"];

const V: &str = "abbrev pub V : Type 0\nV = ⊥\n";

/// Checks `top`, which proves `goal` by the host's axiom, where that axiom is allowed. Whether it is accepted, and what was refused on the way.
fn check(dir: &Path, case: Case, goal: &str) -> (bool, String) {
    let set = "pub mod S where\n  abbrev pub U : Type 0\n  U = Unit\n  pub ruleset set = (U)\n";
    for (library, text) in [
        ("top", format!("t : {goal}\nt = Host.A.a\n")),
        ("Far", format!("{V}\n{set}")),
        ("Other", V.to_string()),
        ("Mid", format!("{}\n{V}", case.line)),
    ] {
        std::fs::create_dir_all(dir.join(library)).expect("made");
        std::fs::write(dir.join(library).join("Lib.antt"), text).expect("written");
    }
    let library = |(name, deps): (&str, &[usize])| match name {
        "Host" => Library {
            source: Source::Plugin,
            ..Library::of_files(name, PathBuf::new(), deps.to_vec())
        },
        _ => Library::of_files(name, dir.join(name), deps.to_vec()),
    };
    let mount = |&(by, library, at): &(usize, usize, &str)| Mount {
        by,
        library,
        at: at.into(),
    };
    let project = Project {
        file: dir.join("antt-project.json"),
        libraries: LIBRARIES.map(library).into(),
        native_extensions: Vec::new(),
        axioms: vec!["Host.A.a".into()],
        mounts: case.mounts.iter().map(mount).collect(),
        unread: Vec::new(),
    };
    antt_terms::with_large_stack(move |stack| {
        let leaves = (["Host.T.{first}"].iter().chain(case.leaves))
            .flat_map(|it| use_tree_at(it, Span::new(0, it.len()), stack).expect("a tree"))
            .map(|it| GuestUse::new(it.path, it.rooted, it.brings));
        let host = Arc::new(Host {
            set: case.set,
            ty: case.ty,
            leaves: leaves.collect(),
        });
        let files = Box::new(ProjectModules::new(project, 0));
        let mut resolve = WithPlugins::new(files, Plugins::new(vec![host]).expect("one plug-in"))
            .expect("its root is a library");
        let checked = check_modules(&["top".into()], &mut resolve, CheckOptions::on(stack))
            .expect("it opens");
        let refused = (checked.modules.iter())
            .flat_map(|m| {
                let errors = m.decls.iter().flat_map(|d| &d.errors);
                (m.stopped.iter().chain(errors)).map(|e| format!("{}: {}", m.name, e.words()))
            })
            .collect::<Vec<_>>();
        let top = checked.module("top").expect("reported");
        (top.verdict().builds(), refused.join("\n"))
    })
}

/// Each case with a goal, and whether `top` proves it; all that is otherwise is told at once.
fn proves(name: &str, cases: &[(Case, &str, bool)], also: impl Fn(&str) -> bool) {
    let dir = std::env::temp_dir().join(format!("antt-e273-{name}-{}", std::process::id()));
    let mut otherwise = Vec::new();
    for (case, goal, yes) in cases {
        let (accepted, refused) = check(&dir, *case, goal);
        if accepted != *yes || !also(&refused) {
            otherwise.push(format!(
                "{case:?}, goal {goal}: accepted {accepted}, refused: {refused}"
            ));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(otherwise.is_empty(), "{}", otherwise.join("\n"));
}

/// The line or the mount leads to the set: the call has it, so the axiom says `Unit` and proves no `⊥`.
#[test]
fn a_set_that_is_led_to_is_used() {
    let cases = [
        (BY_A_LINE, "pub use Far\n", &[][..]),
        (
            BY_A_LINE,
            "pub use Dep as Far\n",
            &[(MID, FAR, "Dep"), (MID, OTHER, "Alt")],
        ),
        (
            &["Near.{V}"],
            "",
            &[(HOST, FAR, "Near"), (HOST, OTHER, "Alt")],
        ),
        (&["Far.{V}"], "", &[]),
    ];
    let cases = cases.map(|(leaves, line, mounts)| Case {
        set: SET,
        ty: CALL,
        leaves,
        line,
        mounts,
    });
    let cases = cases.map(|case| [(case, "Unit {0}", true), (case, "⊥", false)]);
    let not_for_the_set = |refused: &str| !refused.contains("Host.A: ");
    proves("led", cases.as_flattened(), not_for_the_set);
}

/// The same line is turned, or the same two mounts are swapped, or nothing ever led there: the host's module is stopped for want of the set, and the axiom proves nothing.
#[test]
fn a_set_that_is_not_led_to_any_more_stops_the_hosts_module() {
    let cases = [
        (BY_A_LINE, "pub use Other as Far\n", &[][..]),
        (
            BY_A_LINE,
            "pub use Dep as Far\n",
            &[(MID, OTHER, "Dep"), (MID, FAR, "Alt")],
        ),
        (
            &["Near.{V}"],
            "",
            &[(HOST, OTHER, "Near"), (HOST, FAR, "Alt")],
        ),
        (&["Mid.{V}"], "", &[]),
    ];
    let cases = cases.map(|(leaves, line, mounts)| Case {
        set: SET,
        ty: CALL,
        leaves,
        line,
        mounts,
    });
    let cases = cases.map(|case| [(case, "Unit {0}", false), (case, "⊥", false)]);
    let for_the_set =
        |refused: &str| refused.contains("Host.A: ") && refused.contains("needs the set `");
    proves("not-led", cases.as_flattened(), for_the_set);
}

/// The tactic names a built-in set, to which no library's line and no mount leads. A host that does not state its module calls the tactic without it, as before.
#[test]
fn a_built_in_set_that_the_host_does_not_state_does_not_stop_its_module() {
    let case = Case {
        set: "Prim.Native.Nat.Arith.arith",
        ty: "let t : Type 0 = first U in t",
        leaves: &["Far.S.{U}"],
        line: "",
        mounts: &[],
    };
    let cases = [(case, "Unit {0}", true), (case, "⊥", false)];
    proves("built-in", &cases, |refused| !refused.contains("Host.A: "));
}
