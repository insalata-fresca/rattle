### body
```rattle
{
    let last = stack.len() - 1;
    stack.remove(last)
}
```

### proofs/Lib.antt
```antt
from native.List use drop_of_length-le
from std.List use append-nil
from Rattle.core.specs.Lemmas.Auto use auto

pub ruleset default_tactic = (auto, drop_of_length-le, append-nil)
```
