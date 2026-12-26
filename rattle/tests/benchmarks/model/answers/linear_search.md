### body
```rattle
{
    let mut index = 0;
    while index < items.len() {
        if items[index] >= target {
            return index;
        }
        index += 1;
    }
    index
}
```

### proofs/Invariants.antt
```antt
from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where

from Rattle.algorithms.crate.given use linear_search_lower_bound-given
from Rattle.algorithms.specs use Before
from RattleGenerated.Prelude use length, ◌-◌, ◌≤◌

abbrev pub linear_search_lower_bound {𝓁} : linear_search_lower_bound-given {𝓁, _}
linear_search_lower_bound = record {
  loop-index = λ now. (now.index ≤ length now.items.now)
      × Before now.items.now now.target now.index;
  loop-index-measure = λ now. length now.items - now.index;
}
```

### proofs/Lib.antt
```antt
from Rattle.core.specs.Lemmas.Auto use auto
from Rattle.core.specs.Lemmas.Unsafe.Elements use at_bound

pub ruleset default_tactic = (auto, at_bound)
```
