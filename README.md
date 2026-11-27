# oeis-a400520-proof

Lean 4 / mathlib verification of the square-triangular multiplier conjecture in [OEIS A400520](https://oeis.org/A400520).

## Result

The OEIS entry defines `a(n)` as the least positive multiplier `k` such that either `n*k` or `n*k+1` is a square, and either `n*k` or `n*k+1` is triangular, or `-1` if no such `k` exists. It conjectures `a(n) > 0`.

The formal proof establishes a stronger theorem: for every natural `n`, some positive multiple `n*k` is itself both a square and a triangular number. Therefore the OEIS conjecture is true.

The main theorem is in `A400520Lean/Basic.lean`:

```lean
theorem oeis_A400520_conjecture_all (n : Nat) :
    ∃ k : Nat, 0 < k ∧
      (∃ s : Nat, n * k = s ^ 2) ∧
      (∃ r : Nat, n * k = r * (r + 1) / 2)
```

`PROOF.md` contains the mathematical proof sketch, reproduction commands, and a status/novelty audit.

## Verification

The proof was independently rebuilt in the parent verification environment with Lean `4.36.0` and the pinned mathlib dependency:

```sh
lake exe cache get
lake build
```

Build result:

```text
Build completed successfully (6374 jobs).
```

Axiom audit printed by Lean:

```text
'A400520.oeis_A400520_conjecture_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, no `sorryAx`, and no project-specific axiom.

No OEIS editors or other external people have been contacted from this repository.
