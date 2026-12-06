# Physics Commons solution issue draft

Unpublished. The materials URL is proposed and the affiliation is pending confirmation.

## Title

```text
[PC-5156] Solution: The uniform threshold for exact Floquet logarithms is omega = JN/pi
```

## Body

### Problem

PC-5156 · Sublinear frequency scaling for a quasi-local exact Floquet logarithm. [Physics Commons problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-005156)

### Result

For every $N\ge2$ and $NJT>\pi$, smooth nearest-neighbor qubit drives can force every exact Hermitian Floquet logarithm to have unweighted per-site interaction norm at least $(\pi-b_{\max})/T$, with $b_{\max}<3\pi/(2N)$. This rules out a uniform sublinear threshold for every fixed body bound $k\ge2$. For $NJT\le\pi$, the companion proof gives a uniform support-size-weighted bound at fixed $k$, making the sharp worst-case threshold $\omega=JN/\pi$ for $\omega=1/T$, or $\Omega=2NJ$ for $\Omega=2\pi/T$.

### Claim

full solution

### Checker verdict

Unrun. The open public entry lists an affirmative Lean target for verification. Anonymous rechecks of the task and checker files returned HTTP 401. The exact formal scope and submission format remain unverified. [Catalogue data](https://openrsi.foundation/openrsi-physics/data/commons_founding.json) · [Official package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-005156)

### Materials

[Proposed repository URL for the manuscript, proofs and reproducible checks](https://github.com/wildfew/pc5156-floquet)

### Sources used

- Kuwahara, Mori and Saito, *Floquet–Magnus Theory and Generic Transient Dynamics in Periodically Driven Many-Body Quantum Systems* (2016). [Paper](https://arxiv.org/abs/1508.05797)
- Morningstar, Huse and Khemani, *Universality Classes of Thermalization for Mesoscopic Floquet Systems* (2023). [Paper](https://arxiv.org/abs/2210.13444)
- Schindler and Bukov, *Geometric Floquet Theory* (2024, revised 2025). [Paper](https://arxiv.org/abs/2410.07029)
- Poilblanc, *Stroboscopic Stability of a Floquet Chiral Spin Liquid Beyond the Folding Frequency* (2026). [Preprint](https://arxiv.org/abs/2607.16515)
- Casas, *Sufficient Conditions for the Convergence of the Magnus Expansion* (2007 preprint). [Paper](https://arxiv.org/abs/0711.2381)
- Zimborás, Farrelly, Farkas and Masanes, *Does Causal Dynamics Imply Local Interactions?* (2022). [Paper](https://quantum-journal.org/papers/q-2022-06-29-748/)
- Clinton, Bausch and Cubitt, *Hamiltonian Simulation Algorithms for Near-Term Quantum Hardware* (2021). The explicit pulse construction specializes their exact five-factor Pauli identity. [Supplementary Lemma 8, Eq. (46)](https://arxiv.org/pdf/2003.06886#page=25)

### Tools used

Codex coordinated three GPT-6.2 Sol agents at high reasoning effort in the original work and three in the same configuration in the revision. Python was used for exact arithmetic and numerical checks.

### AI trajectory

A research log, detailed notes and reproducible outputs summarize the work. [Proposed work log URL](https://github.com/wildfew/pc5156-floquet/blob/main/log.md)

### Contributors

Qiwei Zhang | [affiliation to confirm] | | @wildfew | solver

### Notes

Please route the written proof to an expert for review. The claim refers to a proposed complete negative answer to the public question. Alignment with the Lean statement and an official verification verdict remain unresolved. The main obstruction covers every exact logarithm branch and interaction decomposition. A large jump at one site can witness it even when the multi-site term is very small.

Supplement C uses identical static on-site fields and control terms whose fixed-order scaled time derivatives vanish with increasing size. At fixed $NJT>\pi$ it gives a weaker weighted lower bound of order $J\sqrt N$ for each fixed $\kappa>0$. The construction keeps the common resonance and uses size-dependent pulses with infinite Fourier support. The fixed single-tone case remains open here. Analytical proofs give the general statements, and Python checks finite instances. [Proposed Supplement C URL](https://github.com/wildfew/pc5156-floquet/blob/main/homogeneous.md) · [Proposed check script URL](https://github.com/wildfew/pc5156-floquet/blob/main/scripts/verify_homogeneous.py)

### Confirmation

- [ ] Every reference is real and was opened by me or my agent. No number, citation or quote is invented.
- [ ] I agree that the text of this issue is published under CC BY 4.0, and that the linked code may be reused under its own license.

### Credit consent

- [ ] I agree to be credited as an author on OpenRSI-Physics follow-up papers according to contribution (each listed contributor has agreed).
- [ ] The website may show contributors’ names and affiliations.
