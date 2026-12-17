# Arithmetic Reconstruction of Masked Fourier Representations

[Read the four-page preprint](paper.pdf) · [Download the responsive HTML](paper.html) · [Numerical results](results.json) · [Kernel replay](replay.txt)

For N divisible by 72, give each index j coprime to six an arbitrary complex value. Use its negative at 2j and 3j, its original value at 6j, and zero outside these groups. Keep only the even frequencies and multiples of three. Can two different signals agree on everything retained?

No. Pair and triple sums let us recover twelve unknowns at a time. At N = 720,720 this permits erasing 240,240 complex coefficients in sixteen conductor sectors. The paper also explains how a question can have a unique answer when the underlying history remains ambiguous.

## Reproduce the experiments

Use Python 3 with NumPy (tested with 2.4.3). No downloads of signals or model weights are needed.

```sh
python -m pip install numpy==2.4.3
python experiment.py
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
```

- [Mask](Mask.lean) proves injectivity of the two folds on the arithmetic signal class.
- [Spectrum](Spectrum.lean) proves uniqueness given a hidden-mode expansion. The complex proofs use Classical.choice.
- [Query](Query.lean) proves the complete-enumeration criterion and a two-witness refutation without Classical.choice.

The recorded replay used the pinned Mathlib revision already compiled and the three source files compiled directly. The paper gives separate hand proofs for the explicit decoder and error bound. No convergence guarantee or maximal mask is claimed.

## Scope

Research preprint, 17 December 2026. The final page situates the calculation relative to Ramanujan subspaces, incomplete Fourier sampling, structured reconstruction, and masked prediction. The construction uses no learned predictor. The memory application is a logical criterion, without an empirical claim about language models.
