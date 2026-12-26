Each pass brings the least value that is left to the front.

### body
```rattle
{
    let mut output = input.to_vec();
    answer::bubble(&mut output);
    output
}
```

### src/answer.rt
```rattle
ghost { from std.List use Perm };
ghost { from Rattle.algorithms.specs.Answer use Least };

#[total]
fn pass(first: &mut i32, rest: &mut [i32])
    ensures least { Least first.new rest.new }
    ensures items { Perm (first.old ∷ rest.old) (first.new ∷ rest.new) }
{
    if let Some((next, tail)) = rest.split_first_mut() {
        pass(next, tail);
        if *next < *first {
            core::mem::swap(first, next);
        }
    }
}

#[total]
pub fn bubble(items: &mut [i32])
    ensures order { specs.Sorted items.new }
    ensures values { Perm items.old items.new }
{
    if let Some((first, rest)) = items.split_first_mut() {
        pass(first, rest);
        bubble(rest);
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

abbrev pub answer-pass-size : MutValue ℤ → MutValue (List ℤ) → ℕ
answer-pass-size _ rest = length rest.old

abbrev pub answer-bubble-size : MutValue (List ℤ) → ℕ
answer-bubble-size items = length items.old
```

### proofs/Lib.antt
```antt
from Prim.Native.Nat use zero, suc
from native.Bridge use le_prop
from native.List use drop_of_length-le
from std.List use append-nil
from RattleGenerated.Prelude use List, ℤ, ◌∷◌
from Rattle.core.specs.Lemmas.Auto use auto
from Rattle.core.specs.Lemmas.Unsafe.Elements use at_bound
from Rattle.core.specs.Lemmas.Lists use moves_to
from Rattle.algorithms.specs use Sorted
from Rattle.algorithms.specs.Answer use Least
from std.List use Perm
use std.List.Perm

-- A pass permutes the whole slice, and the recursion only the tail.
pub pass_then_sort : (x y : ℤ) (xs ys zs : List ℤ)
    → Perm (x ∷ xs) (y ∷ ys) → Perm ys zs → Perm (x ∷ xs) (y ∷ zs)
pass_then_sort x y xs ys zs pass sort = Perm.trans pass (Perm.cons y sort)

pub swap_after : (x y z : ℤ) (xs ys : List ℤ)
    → Perm (y ∷ xs) (z ∷ ys) → Perm (x ∷ y ∷ xs) (z ∷ x ∷ ys)
swap_after x y z xs ys pass = Perm.trans (Perm.cons x pass) (Perm.swap z x ys)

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
    pass_then_sort, swap_after, prepend, least_moves)
```
