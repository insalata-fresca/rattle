### body
```rattle
{
    match tree {
        Tree::Empty => return false,
        Tree::Node(value, left, right) => {
            if key < *value {
                return bst_search(left, key);
            }
            if *value < key {
                return bst_search(right, key);
            }
            true
        }
    }
}
```

### proofs/Invariants.antt
```antt
from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where

from Rattle.algorithms.specs use Tree, empty, node
from RattleOwnership.References use RefValue
from RattleGenerated.Prelude use ℕ, ℤ, ◌+◌

abbrev pub size : Tree → ℕ
size empty = 0
size (node _ left right) = size left + size right + 1

abbrev pub bst_search-size : RefValue Tree → ℤ → ℕ
bst_search-size tree _ = size tree.now
```
