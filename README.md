# Arithmetic Reconstruction of Masked Fourier Representations

**[Read the paper on GitHub Pages](https://hypatiaa.github.io/Arithmetic-Fourier-Reconstruction/paper.html)** · [PDF](https://hypatiaa.github.io/Arithmetic-Fourier-Reconstruction/paper.pdf) · [Numerical results](results.json) · [Kernel replay](replay.txt)

For N divisible by 72, give each index j coprime to six an arbitrary complex value. Use its negative at 2j and 3j, its original value at 6j, and zero outside these groups. Keep only the even frequencies and multiples of three. Can two different signals agree on everything retained?

No. Pair and triple sums let us recover twelve unknowns at a time. At N = 720,720 this permits erasing 240,240 complex coefficients in sixteen conductor sectors. The paper also explains how a question can have a unique answer when the underlying history remains ambiguous.

## The even-grid limit

At N = 720,720 only 96 of 240 whole sectors are needed. We can erase **144 sectors (440,440 bins)**, including all sixteen above. This is optimal among selections using only even frequencies. The theorem concerns sector count, without a global bound on mixed grids.

[Proof guide](SECTOR_LIMIT.md) · [Lean theorem](Capacity.lean) · [Kernel receipt](sector-replay.txt) · [All 96 witnesses](sectors.json)

## Reproduce the experiments

Use Python 3 with NumPy (tested with 2.4.3). No downloads of signals or model weights are needed.

```sh
python -m pip install numpy==2.4.3
python experiment.py
python sectors.py
```

Compare with [results.json](results.json). Floating-point errors may vary across platforms. The five-pass comparison uses the top conductor only. The explicit inverse in [decoder.py](decoder.py) uses the wider mask. The skill reported in JSON is one minus squared complex error divided by squared ground-truth norm on hidden bins at pass five.

## Check the proofs

Use elan and the pinned Lean toolchain. From this directory run

```sh
lake update
lake exe cache get
lake build
lake env leanchecker Mask
lake env leanchecker Spectrum
lake env leanchecker Query
lake env leanchecker Stability
lake env leanchecker EvenGrid
lake env leanchecker SectorLimit
lake env leanchecker Critical
lake env leanchecker Capacity
```

- [Mask](Mask.lean) proves injectivity of the two folds on the arithmetic signal class.
- [Spectrum](Spectrum.lean) proves uniqueness given a hidden-mode expansion. The complex proofs use Classical.choice.
- [Query](Query.lean) proves the complete-enumeration criterion and a two-witness refutation without Classical.choice.

- [Stability](Stability.lean) verifies the arithmetic fold identities, inverse, and sharp stability estimate. See [the replay receipt](replay.txt).

## Sharp stability

If each of the twelve selected fold coordinates changes by at most ε in complex modulus, every reconstructed sample changes by at most 10ε in exact arithmetic. Independent unit errors can attain 10 at index 10 (zero-based). This concerns the fold inputs, without a claim of sharpness for Fourier-bin noise. Integer recovery by rounding real parts is guaranteed for ε strictly below 1/20.

The replay used the pinned, precompiled Mathlib revision. The complex stability results depend on propext, Classical.choice, and Quot.sound. The sector extension also proves finite inversion. Floating-point code and iterative convergence are outside the proofs.

## Scope

Research preprint, 17 December 2026. The final page situates the calculation relative to Ramanujan subspaces, incomplete Fourier sampling, structured reconstruction, and masked prediction. The construction uses no learned predictor. The memory application is a logical criterion, without an empirical claim about language models.
