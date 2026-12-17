# Mixed grids and the cost of a sector

17 December 2026 · [Paper](https://hypatiaa.github.io/Arithmetic-Fourier-Reconstruction/paper.html)

## The 180-sector construction

From the 96 retained even sectors, drop the 37 listed in [extended.json](extended.json) and add conductor 240,240. The new mask keeps 60 sectors and 318,620 coefficients. It hides 402,100 coefficients. All sixteen original erasures remain hidden. This improves the sector count at the expense of 38,340 additional bins relative to the even grid. The [receipt](large-replay.txt) records a nonzero determinant of 3,581,769 modulo 4,324,321 for the 7,740-row minor, plus a seeded comparison of all its rows with a direct full-length transform.

Run `python -B verify_large.py` with NumPy and assertions enabled. To regenerate the search use `python -B extend.py` in a separate copy, since it replaces extended.json at every improvement. Search and verification use the same transfer formula. The verifier reverses both axes and transposes, preserving the determinant. It recomputes elimination with different blocks. In both scripts, binary64 matrix products use at most 192 terms with factors reduced modulo p. Including a subtraction, every partial result is below 2^53 in absolute value. The products and sums of these integers are exact. Verification uses quotient estimates followed by residue correction. The full transform check compares one linear combination of all columns and cannot independently certify every entry.

These certificates rely on the mathematical reduction below, the programs, and exact arithmetic on the executing platform. The upper bounds have separate Lean proofs. No optimal mask or mixed stability constant is claimed.

## Earlier constructions

**Yes.** Starting from the 96 retained even sectors in [the paper](https://hypatiaa.github.io/Arithmetic-Fourier-Reconstruction/paper.html), restore the whole sector of conductor 18,480 and erase the following 25 even sectors.

    6 12 18 30 42 60 66 78 84 90 126 132 156 210 198 234 330 390 420 462 630 660 546 780 924

This leaves 72 sectors and 282,404 bins. Hence 168 of 240 sectors and 438,316 of 720,720 bins are missing. The original sixteen conductors remain missing. The restored frequencies have gcd with N equal to 39 and hence are odd multiples of three. This was the intermediate 168-sector example. Compared with the published mask this saves 24 sectors but **costs 2,124 additional complex coefficients**.

| Added conductor | Even sectors dropped | Erased sectors | Retained bins | Minor size | Determinant mod 4,324,321 |
|---|---:|---:|---:|---:|---:|
| 6,864 | 21 | 164 | 281,220 | 980 | 3,089,989 |
| 18,480 | 25 | 168 | 282,404 | 1,716 | 1,846,933 |

## Why one nonzero minor suffices

Use the complex arithmetic class and notation of sections 1 and 4 of the paper. Write A for the original 96-sector measurement and D for its explicit linear decoder (rectangle followed by pair inversion and expansion). Then DA is the identity on admissible signals. Let J denote the deleted even frequencies and B the restored odd measurements. For any admissible difference x invisible to the new selection, Ax is supported in J. Writing u for the missing coefficients and E for zero insertion, we have x = DEu and BDEu = 0. Thus an invertible square row minor of BDE proves uniqueness. Nothing requires arbitrary vectors Eu to be valid measurements.

The exact matrix evaluated here is M times BDE, where N = 720720, M = N/2 and h = N/12. For a primitive Nth root w, all entries are in the cyclotomic ring with 2 inverted. The prime p = 4324321 equals 6N + 1. Trial division verifies primality. The element 2515964 has exact order N by testing N and N divided by each distinct prime factor. Since p does not divide N, this element is a root of the Nth cyclotomic polynomial by the factorization of X^N − 1 and its exact order. Sending w to this element defines a ring homomorphism. A determinant that was zero over the complex numbers would reduce to zero. Both displayed residues are nonzero. This is an exact computer-assisted rank certificate, subject to the implementation, rather than a tolerance-based numerical rank estimate.

## Reconstructing the matrix

For a deleted full bin m, the unnormalized inverse even transform is R(n) = w^(mn). The rectangle P = R(n) − R(a) − R(b) + R(c) consists of four characters with multipliers 1, 1−45045, 1+40040 and 1−45045+40040, with signs +, −, −, +. Here a = n+45045(−n mod 4), b = n+40040(n mod 9), c = a+b−n modulo M. All tested m are divisible by four. This justifies replacing the first reduced shift by −n because 4·45045 = N/4. For the second, 9·40040 = N/2. The code enforces the first restriction.

For each resulting frequency L, expand the pair inverse in the four basis terms w^(sLj), s in {1,2,3,6}. Its coefficients for each block i come from §4. Multiplication by t in {1,2,3,6} contributes only when i < 12/t, with the prescribed sign and phase w^(−kti h) at output k. The remaining sum over cores j from 1 through h is

    S(r) = (w^r + w^(5r)) · sum over 0 ≤ u < h/6 of w^(6ru),  r = sL − kt.

[mixed.py](mixed.py) evaluates this geometric sum, including the denominator-zero case. Products and dot products use signed 64-bit integers with modular reduction between operations. Neither floating-point rank nor machine learning enters the certificate.

## Reproduction

For the two smaller certificates run **python -B recheck.py** with NumPy. This reads [minor.json](minor.json) and [larger.json](larger.json). Rows are ordered physical frequencies. Columns follow the listed conductor order, then increasing bin order within each conductor. [recheck.py](recheck.py) transposes the matrix and reverses both axes, preserving its determinant, and applies independent modular elimination. [check_mixed.py](check_mixed.py) also tests one seeded combination per mask using a full-length modular transform and the time-domain decoder. That cross-check tests the implementation and does not substitute for the determinant argument. See [the receipt](mixed-replay.txt). Run python -B minor.py to regenerate the selected row lists. [seek_mixed.py](seek_mixed.py) is a heuristic search tool, not an exhaustive optimizer.

The public even-grid upper bound applies only when all retained conductors divide M. The new conductor does not divide M. There is no contradiction.
