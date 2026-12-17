# How far can the Fourier mask grow?

17 December 2026 · Follow-up to *Arithmetic Reconstruction of Masked Fourier Representations*

At N = 720,720 we can erase **128 additional whole conductor sectors** beyond the 16 in the paper. The resulting mask is maximal under inclusion. It also erases the largest possible number of sectors among all designs that discard every odd frequency. Whether a different design retaining some odd frequencies can erase more sectors while still hiding the original 16 is open.

| Mask | Erased sectors | Erased bins | Retained bins |
|---|---:|---:|---:|
| Top conductor | 1 | 138,240 | 582,480 |
| Paper, indices coprime to 6 | 16 | 240,240 | 480,480 |
| All odd indices | 48 | 360,360 | 360,360 |
| All odd indices and multiples of 16 or 18 | 144 | 440,440 | 280,280 |

Counts refer to whole complex Fourier coefficients including DC. A conductor is the order N/gcd(k,N). The last mask erases 60% of the sectors and about 61.11% of the bins. There is no claim of optimality by bin count. The signal class is the full complex class defined by [Rules](Mask.lean). Individual Möbius values outside the multiplication and zero rules are never assumed.

## 1. Why the even grid suffices

Let M = N/2 = 360,360 and h = N/12 = 60,060. The even coefficients are the length-M transform of P(n) = x(n) + x(n+M). Consider a difference x with zero P. For a core j ≤ h write yᵢ = x(j+ih). Core indices are coprime to 6. The pair sums at 2j, 3(j+h), and 6j force

- y₀ + y₃ = 0,
- y₁ + y₃ = 0,
- y₀ + y₁ = 0.

So y₀ = y₁ = 0. Applying the pair identity and the multiplication rules to the remaining shifts clears every core, and hence the whole signal. In the paper’s notation the decoder can now start with y₀ = (P(6j) − T₁ + D₀)/2. This replaces the triple sum. The previous sharp stability constant concerns a different set of inputs.

## 2. Why part of the even grid can also disappear

Keep physical bins 2k where 8 does not divide k and 9 does not divide k. Equivalently retain the 96 conductors M/d with d dividing h. They are also precisely 6 times the divisors of h.

An invisible difference on the M-grid has Fourier support on multiples of 8 or 9. By Fourier inversion it is a sum of a function with period M/8 = 45,045 and a function with period M/9 = 40,040. Therefore it satisfies a rectangle identity. Use physical sample indices here, wrapping modulo M.

- Shift n by a multiple of 45,045 to make a divisible by 4.
- Shift n by a multiple of 40,040 to make b divisible by 9.
- Apply both shifts to reach c = a + b − n. The first shift preserves divisibility by 9 and the second preserves divisibility by 4.

Thus P(n) + P(c) = P(a) + P(b). All three other corners vanish because the rules force zeros at multiples of 4 or 9. Consequently P(n) = 0. Section 1 proves uniqueness.

For decoding, inverse-transform the retained even grid with zeros elsewhere to obtain R. Apply the same identity to P − R to get P(n) = R(n) − R(a) − R(b) + R(c). Only the retained values are needed.

## 3. Why no retained sector can be dropped

Take any retained folded frequency k and a primitive Mth root ζ. Define an admissible signal by assigning ζ^(6kt) at n = M + 1 + 6t for 0 ≤ t < h and zero elsewhere. These are core indices in the second half, so every prescribed multiple is out of range. Its pair fold has nonzero Fourier coefficients exactly at indices l congruent to k modulo h. Within the selected grid, all those coefficients belong to the same conductor. Deleting that sector makes the signal and zero indistinguishable.

**The smallest example** uses k = h, producing a signal of zeros and ones. The only retained physical bins that see it are 120,120 and 600,600. Both have conductor 6. Removing that sector hides the difference even for ternary inputs. The other 95 general witnesses may require complex values.

## 4. Why swapping even sectors cannot improve the count

For every d dividing h, use the same signal with k = d. Every successful even-grid design must see one l congruent to d modulo h. Such an l has gcd(l,h) = d. Its conductor q = M/gcd(l,M) fixes that value through gcd(M/q,h). One conductor can therefore cover only one of the 96 required values of d. At least 96 sectors are necessary and 240 − 96 = 144 is the maximum deletion count in this family. The obstruction uses the second half of a signal. Odd frequencies can see that half differently, so this argument cannot exclude other designs.

## Verification

- [EvenGrid.lean](EvenGrid.lean) proves the pair-fold kernel and finite Fourier inversion.
- [SectorLimit.lean](SectorLimit.lean) proves the rectangle argument and reconstruction on the retained folded grid.
- [Critical.lean](Critical.lean) constructs the complex witnesses and proves the loss of uniqueness for any one further deletion.
- [Capacity.lean](Capacity.lean) proves the sector counts, bridges the full and folded transforms, and states the positive and upper-bound results as full_recovery and at_most_144. Lean stores sample 1 at Fourier index 0. Python stores sample N at index 0. This cyclic shift multiplies each bin by a known unit phase and preserves the equality tests.
- [Replay](sector-replay.txt) records hashes, toolchain, and axioms. With the project dependencies installed, use lake build followed by lake env leanchecker for each listed module.
- [Numerical test](sectors.py) runs with python -B sectors.py and NumPy. [Results](sectors.json) include every retained sector and the visible physical bins of its witness. The two tested maximum absolute sample errors were 6.04 × 10⁻¹⁵ or less for Möbius and 9.91 × 10⁻¹⁵ or less for independent complex cores. These are observed floating-point errors. The Lean proofs establish exact uniqueness and failure, independently of this implementation.
