# Lower-bound proof log

## 2026-12-06

- Read entry PC-005156 from the downloaded public Physics Commons catalogue. The requested guarantee ranges over all drives under the fixed-body and per-site strength caps and over all Hermitian logarithm branches. The frequency convention is $\omega=1/T$.
- Placed a resonance at $-1$ by choosing on-site angles summing to $\pi$. Used explicit binary corrections strictly smaller than one in aggregate to separate every proper subset sum while keeping $b_{\max}<JT$ for any $NJT>\pi$.
- Used the remaining time for the exact two-state rotation $e^{-i\delta R}$. Proved short-time reachability by spanning the Lie algebra with arbitrarily short conjugations, then applying the inverse function theorem to their product. Proved the Lie algebra generation for nearest-neighbor Pauli controls by induction. Smooth pulse replacement preserves each signed pulse area.
- Classified every Hermitian logarithm from the simple spectrum after splitting the resonance. Unequal branch integers on the cat pair force a full-support matrix element. Equal branch integers force a $2\pi$ change in the cumulative integer lifts along every monotone spin path. The first single-step estimate loses $2b_i$ in the diagonal change and yields the lower constant $\pi-b_{\max}$ after dividing by two.
- Checked the scalar-support convention and found a single-site branch shift attaining the lower constant as $\delta$ tends to zero. The exact limit concerns the split propagators. For the unsplit propagator, proved equality with the cost of the displayed on-site generator for $N\ge3$, where two proper strings can form the required single-spin edge.
- Computed the exact dimensionless operator-norm distance from the on-site generator to the set of logs of the split unitary from the two-by-two endpoint block. Used compactness of bounded supported decompositions modulo scalar phases for finite-volume stability. The same argument passes the obstruction to trigonometric polynomial waveforms by Fejér approximation at fixed volume.
- Checked that the lower bound excludes every proposed uniform threshold falling below $N/\pi$ at arbitrarily large volumes. The first upper-bound argument covered a fixed strict margin below $\pi$.

### Inclusive threshold and manuscript integration

- Reviewed the completed upper-bound proof at $NJT=\pi$. Its integrated incidence estimate gives angular clearance of order $q$, the total multi-site action. The propagator approximation has an error proportional to $q$, which cancels the inverse-clearance factor in the resolvent bound for the logarithm. [Exact upper bound](../upper-bound.md)
- Promoted the frequency result to an equivalence for arbitrary $f$, with eventual quantifiers in both directions. Included the exact branch choice, the endpoint proof mechanism, the explicit pulse theorem, and the relation to finite-time local measurements in the main manuscript. [Main manuscript](../paper.md)
- Added direct primary citations for truncated Floquet–Magnus estimates, mesoscopic thermalization, generator obstructions in quantum cellular automata, and the five-pulse synthesis used in the explicit variant.
- Reran the spectral and branch checks, the high-precision pulse replay, and the finite-matrix endpoint checks. Each script completed successfully. Checked Markdown links and heading anchors in the integrated files. [Verification](../verification.md)
