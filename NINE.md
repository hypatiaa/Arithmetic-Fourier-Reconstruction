# Two reconstruction capacities on one mask

[Read §§9–10](https://hypatiaa.github.io/Arithmetic-Fourier-Reconstruction/paper.html#capacities) · [Lean replay](nine-replay.txt) · [Universal counterexample replay](universal-replay.txt) · [Independent computations](sweep-check.txt)

For N = 720,720, order entire conductors by decreasing size. The sixth deletion leaves exactly the frequencies with gcd(k,N) > 6. For this deletion order and the bounded real class, universal capacity is at most five and capacity for the supplied recording is at least six. Neither threshold is claimed sharp. The 180–203 bounds apply to a separate optimization with a different mask constraint.

## Common model

Index the DFT by residues, storing sample N at zero. The core coordinates at j coprime to 6 belong to [−1,1]. For each t in 1,2,3,6, the sample at tj carries sign +,−,−,+ respectively if in range. Positions divisible by 4 or 9 vanish. Thus off-core values in the parameter function have no effect. Uniqueness is equality of the entire signal.

- [Sixth](Sixth.lean) and [SixthFourier](SixthFourier.lean) give the original FVLT ternary witness, visibility test, strict kernel growth, and no universal decoder. The two saved outputs are included for the original equality checks. Those equalities concern files, without verifying how a solver generated them.
- [Universal](Universal.lean) transports the witness and zero to the same bounded real model as the positive result. The theorem `Sweep.universal_fails` requires no native decision axiom.
- [FoldReview](FoldReview.lean) uses Mathlib's complex DFT to deduce equality of all the required folds. The eight fold orders are 7, 8, 9, 10, 11, 12, 13, and 15.
- [Sweep](Sweep.lean) computes two flags at each core using only the reference bytes. A true flag certifies a one-sided bound on the difference of a competitor from the reference. A bound at ±1 supplies the initial flags. A zero-sum fold forces a term to be nonpositive if every other signed term is nonnegative, and conversely. Propagation uses only the previous state. This is a certificate of uniqueness relative to a candidate, not a blind decoder.
- [Enclosure](Enclosure.lean) proves the invariant and `unique_of_closed` for any sweep count. The Fourier implication, propagation, and conditional uniqueness proof use only standard Lean axioms.
- [Nine](Nine.lean) checks the complete count trace from 240,240 to zero. [Instance](Instance.lean) checks the raw recording equals the signed extension of its core and proves `Sweep.singleton`. Existence and uniqueness hold among real bounded signals, including competitors with noninteger values.

## Trust and reproduction

Run `bash replay-nine.sh` after preparing the pinned Mathlib checkout as described in the [README](README.md). The script accepts an alternate Lake project directory with the same Mathlib revision. It compiles fresh copies and calls leanchecker. The published run checked Universal separately against the same fresh build. The output records the axiom dependencies. The two concrete checks use `native_decide`. The compiler and runtime are trusted for `trajectory` and `file_check`. Kernel replay checks the derivations that use these declarations and does not recompute native results by kernel reduction. There are no sorry dependencies.

The recording comprises 720,720 bytes in ASCII, one of +, -, or 0 per sample. SHA-256 is `cd84623cfc9802ad1177a4056ade8491ad8abe476e220e260d1602b6b358d9fa`. A separate prime-product sieve checks that these bytes encode the Möbius function. The Lean theorem concerns the bytes. No formal identification with Mathlib's Möbius function is claimed.

## Blind interval reconstruction and independent check

Use Python 3, NumPy, and SciPy with assertions enabled. To isolate the decoder, copy only [interval.py](interval.py) and [input.npz](input.npz) into an empty directory and run the first command. For the remaining commands run in the repository root with the decoded file present.

```sh
python -B interval.py . decode
python -B interval.py . compare
python -B audit_sweep.py .
```

The optional command `python -B interval.py . prepare` regenerates the eight integer fold arrays from reference.txt and overwrites input.npz. These sums are an exact representation of visible information. No numerical inversion of noisy Fourier data is assumed. The decoder never reads a candidate during the decode step. Starting with [−1,1] at each coordinate, it isolates each signed occurrence using bounds on the sum of all other occurrences, then intersects the intervals simultaneously. [The sparse check](audit_sweep.py) uses a different matrix implementation. Both reproduce the same unresolved counts as the Lean sign certificate on this recording. This agreement is not a proof of general algorithmic equivalence. Nine is the observed and certified stopping time of this procedure, without any claim of minimality among recovery methods.
