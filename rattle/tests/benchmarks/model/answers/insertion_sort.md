Each value is put into the part behind it, which is sorted already.

### body
```rattle
{
    let mut output = input.to_vec();
    answer::insertion(&mut output);
    output
}
```

### src/answer.rt
```rattle
ghost { from std.List use Perm };
ghost { from Rattle.algorithms.specs.Answer use Least };

#[total]
fn insert(first: &mut i32, rest: &mut [i32])
    requires { specs.Sorted rest.old }
    ensures order { specs.Sorted (first.new ∷ rest.new) }
    ensures items { Perm (first.old ∷ rest.old) (first.new ∷ rest.new) }
{
    if let Some((next, tail)) = rest.split_first_mut() {
        if *next < *first {
            core::mem::swap(first, next);
            insert(next, tail);
        }
    }
}

#[total]
pub fn insertion(items: &mut [i32])
    ensures order { specs.Sorted items.new }
    ensures values { Perm items.old items.new }
{
    if let Some((first, rest)) = items.split_first_mut() {
        insertion(rest);
        insert(first, rest);
    }
}
```

### specs/Answer.antt
```antt
from RattleGenerated.Prelude use List, Some, ℕ, ℤ, ◌≡◌, ◌≤ℤ◌
from native.List use get_elem?

abbrev pub Least : ℤ → List ℤ → Type 0
Least first rest = (i : ℕ) (x : ℤ) → get_elem? rest i ≡ Some x → first ≤ℤ x
```

### proofs/Invariants.antt
```antt
from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where

from RattleOwnership.References use MutValue
from RattleGenerated.Prelude use List, length, ℕ, ℤ

abbrev pub answer-insert-size : MutValue ℤ → MutValue (List ℤ) → ℕ
answer-insert-size _ rest = length rest.old

abbrev pub answer-insertion-size : MutValue (List ℤ) → ℕ
answer-insertion-size items = length items.old
```

### proofs/Lib.antt
```antt
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where

from Prim.Native.Nat use zero, suc
from native.Bridge use le_prop
from native.List use drop_of_length-le
from std.List use append-nil
from RattleGenerated.Prelude use List, inl, inr, refl, ℤ, ◌∷◌, ◌<ℤ◌
from Rattle.core.specs.Lemmas.Auto use auto
from Rattle.core.specs.Lemmas.Unsafe.Elements use at_bound
from Rattle.core.specs.Lemmas.Lists use moves_to
from Rattle.algorithms.specs use Sorted
from Rattle.algorithms.specs.Answer use Least
from std.List use Perm
use std.List.Perm
use Rattle.algorithms.crate.needs as needs

pub sort_then_insert : (x y : ℤ) (xs ys zs : List ℤ)
    → Perm xs ys → Perm (x ∷ ys) (y ∷ zs) → Perm (x ∷ xs) (y ∷ zs)
sort_then_insert x y xs ys zs sort ins = Perm.trans (Perm.cons x sort) ins

pub swap_before : (x y : ℤ) (xs ys : List ℤ)
    → Perm (x ∷ xs) ys → Perm (x ∷ y ∷ xs) (y ∷ ys)
swap_before x y xs ys ins = Perm.trans (Perm.swap y x xs) (Perm.cons y ins)

pub sorted_tail : (x : ℤ) (xs : List ℤ) → Sorted (x ∷ xs) → Sorted xs
sorted_tail x xs order i j a b lt = order (suc i) (suc j) a b (omega)

pub prepend : (x : ℤ) (xs : List ℤ) → Least x xs → Sorted xs → Sorted (x ∷ xs)
prepend x xs least order zero zero a b lt = absurd omega
prepend x xs least order zero (suc j) a b lt = λ first at. grind (auto, least j b at)
prepend x xs least order (suc i) zero a b lt = absurd omega
prepend x xs least order (suc i) (suc j) a b lt = order i j a b (omega)

-- Trace an output index back through a permutation to recover its lower bound.
pub least_moves : (x : ℤ) (xs ys : List ℤ) → Least x xs → Perm xs ys → Least x ys
least_moves x xs ys least perm i v found =
    ∥∥₁_rec (hlevel le_prop) (λ moves.
      let (j, at) = moves_to moves i v found in least j v at) (Perm.symm perm)

pub ruleset default_tactic = (auto, drop_of_length-le, append-nil, at_bound, Perm.refl, Perm.cons,
    sort_then_insert, swap_before, sorted_tail, prepend, least_moves)

-- The first value of a sorted slice bounds every element of its tail.
head_least : (x : ℤ) (xs : List ℤ) → Sorted (x ∷ xs) → Least x xs
head_least x xs order i a at = grind (auto, order 0 (suc i) x a omega refl at)

inserted : (x y : ℤ) (xs ys : List ℤ)
    → Sorted (y ∷ xs) → y <ℤ x → Perm (x ∷ xs) ys → Sorted ys → Sorted (y ∷ ys)
inserted x y xs ys sorted less perm order =
    prepend y ys (least_moves y (x ∷ xs) ys lower perm) order
  where
    lower : Least y (x ∷ xs)
    lower zero v at = grind auto
    lower (suc i) v at = head_least y xs sorted i v at

pub answer-insert-insert-requires {𝓁} : needs.answer-insert-insert-requires-goal {𝓁}
answer-insert-insert-requires known =
    sorted_tail known.in-Some.field-0.0.old known.in-Some.field-0.1.old (grind auto)

pub answer-insert-returns-clause-order {𝓁} : needs.answer-insert-returns-clause-order-goal {𝓁}
answer-insert-returns-clause-order known =
    elim known.after-match-split_first_mut.branch [
    | inl way ↦ elim way.if-next-first.branch [
      | inl swapped ↦
          let fact = inserted known.args.first.old way.in-Some.field-0.0.old
                way.in-Some.field-0.1.old (way.in-Some.field-0.0.new ∷ swapped.borrow-insert.new)
                (grind auto) swapped.if-next-first.is (grind auto) swapped.insert.ensures.order in
          grind auto
      | inr kept ↦ grind (auto, head_least, prepend)
    ]
    | inr done ↦ grind (auto, at_bound)
    ]
```
