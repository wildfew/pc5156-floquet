# PC-005156 · The sharp threshold for exact Floquet logarithms

Qiwei Zhang

[English](#english) · [中文](#中文) · [Reproduce the checks](#reproduce-the-checks)

[Submitted Lean proof](submission/Solution.lean) · [Lean 4.35.0 output](check_output.txt) · [Redacted Codex trajectory](trace/README.md)

## English

**For classes that include two-body drives, the sharp worst-case threshold is $\omega=JN/\pi$ in cycles per unit time, or $\Omega=2NJ$ in angular frequency, with equality included in the upper guarantee.** Here $N$ is the number of sites, $J$ is the per-site interaction budget, and $\omega=1/T$ and $\Omega=2\pi/T$. With $\hbar=1$, $2NJ$ is also the largest instantaneous many-body energy width permitted by the budget. For every fixed body bound $k$, all drives with $NJT\le\pi$ on finite-dimensional sites admit an exact Hermitian Floquet logarithm with a uniformly bounded support-size-weighted interaction norm. For every $N\ge2$ and $NJT>\pi$, smooth nearest-neighbor qubit drives can force *every* exact logarithm to have unweighted per-site interaction strength at least $(\pi-O(N^{-1}))/T$. Thus the proposed uniform sublinear threshold fails for $k\ge2$. On-site drives alone admit a uniform bound at every frequency. [Physics Commons PC-5156](https://openrsi.foundation/openrsi-physics/#commons/p/PC-005156) · [Manuscript](paper.md)

The cat-state construction splits two polarized states that meet at phase $-1$. Different integer lifts of the two cats force a matrix element of order $1/T$ between states that differ on every site. Equal lifts force a dimensionless jump of nearly $2\pi$ along a single-spin edge. In this second case a logarithm can realize the jump with a field of order $1/T$ at one site and an arbitrarily weak multi-site term as the splitting shrinks. For $NJT\le\pi$, the multi-site interaction budget supplies both a gap from the logarithm branch cut and a matching factor in the approximation error. The upper bound covers the two matched conventions in which both decompositions allow a zero-cost empty-support scalar or both use nonempty supports. [Upper-bound proof](upper-bound.md)

A homogeneous-field construction removes the site-by-site binary tuning. For $N\ge4$ and fixed $x=NJT>\pi$, all static on-site fields equal $\pi J/x$ and every fixed-order time derivative of the control tends to zero in the per-site norm scaled by $J^{r+1}$. Every exact logarithm still obeys $\mathcal L_\kappa(K)\ge J\sqrt N/(x\sqrt{M_\kappa})$ for fixed $\kappa>0$, where $M_\kappa=\sup_{m\ge1}m e^{-\kappa m}$. This is a weaker, weighted obstruction. The construction retains an exact common resonance and size-dependent pulses with infinitely many harmonics. [Supplement C](homogeneous.md)

The main obstruction and its explicit pulse version choose waveforms for each size and can require extremely small pulse areas. Their stability guarantees are for each finite system. Fixed single-tone drives, size-independent bandwidth restrictions and typical heating behavior remain separate questions. The result concerns the exact period map on the full Hilbert space. [Main manuscript](paper.md) · [Explicit pulse construction](constructive.md) · [Source notes](sources.md)

Lean 4.35.0 with Mathlib v4.35.0 compiled the submitted proof of the registered negative target `sublinear_frequency_obstruction`. The proof uses the definitions from the official challenge and takes `d = k = 2`. [Compiler output](check_output.txt) · [Physics Commons checker update](https://github.com/OpenRSI-Foundation/physics-commons/issues/263#issuecomment-7456829020)

Codex coordinated GPT-6.2 Sol subagents at high reasoning effort for the original research, the revision, and the Lean formalization. The research log records the initial mathematical and numerical work. [Research log](log.md)

## 中文

**若允许二体相互作用，最坏情形下的尖锐频率阈值为 $\omega=JN/\pi$，即角频率 $\Omega=2NJ$。上界包含等号。** 其中 $N$ 是格点数，$J$ 是逐格点相互作用强度上限，$\omega=1/T$，$\Omega=2\pi/T$。在 $\hbar=1$ 的单位下，$2NJ$ 也是这一强度预算允许的最大瞬时多体能谱宽度。每个格点的希尔伯特空间均为有限维。对任意固定的相互作用体数上限 $k$，当 $NJT\le\pi$ 时，每个驱动都有精确的厄米 Floquet 对数，其按支撑格点数指数加权的逐格点相互作用范数一致有界。对任意 $N\ge2$ 和 $NJT>\pi$，可以构造平滑的最近邻量子比特驱动，使任意精确对数的未加权逐格点范数至少为 $(\pi-O(N^{-1}))/T$。因此，只要允许二体相互作用，就不存在统一的次线性频率阈值。纯单格点驱动在任意频率下均有一致界。[Physics Commons 原题](https://openrsi.foundation/openrsi-physics/#commons/p/PC-005156) · [主论文](paper.md)

猫态构造在相位 $-1$ 处劈裂两个全极化态。若两个猫态选用不同的整数分支，精确 Floquet 哈密顿量在两个极化态之间的矩阵元为 $1/T$ 量级。若选用相同分支，则至少一条单自旋翻转边产生接近 $2\pi$ 的无量纲跃变。后一情形可以用单个格点上 $1/T$ 量级的场实现跃变，同时多格点项可随劈裂减小而任意弱。当 $NJT\le\pi$ 时，多格点项的作用量既给出避开对数分支割线的相位余量，也使传播子误差带有相同的小因子，因此上界在端点依然一致。驱动和对数的分解采用相匹配的标量项约定，二者同时允许零代价的空支撑项，或同时只使用非空支撑。[上界证明](upper-bound.md)

附录 C 的均匀场构造去除了逐格点的二进制微调。对 $N\ge4$ 和固定的 $x=NJT>\pi$，各格点的静态场系数均为 $\pi J/x$。任意固定阶数 $r$ 的控制项时间导数，其逐格点范数除以 $J^{r+1}$ 后随 $N$ 趋于零。对每个固定的 $\kappa>0$，任意精确对数仍满足较弱的加权下界 $\mathcal L_\kappa(K)\ge J\sqrt N/(x\sqrt{M_\kappa})$，其中 $M_\kappa=\sup_{m\ge1}m e^{-\kappa m}$。这个构造保留共同的精确共振，脉冲随尺寸变化且含有无穷多个谐波。[附录 C](homogeneous.md)

主反例及其显式脉冲版本按系统尺寸选择驱动，可能需要很小的脉冲面积。稳定性估计针对给定有限系统。固定单频驱动、与尺寸无关的带宽约束以及典型热化行为仍是独立问题。本文研究整个希尔伯特空间上的精确周期传播子。[显式脉冲构造](constructive.md) · [文献说明](sources.md)

递交文件在官方定义下以 `d = k = 2` 证明已登记的否定命题 `sublinear_frequency_obstruction`，并已通过 Lean 4.35.0 和 Mathlib v4.35.0 编译。[编译输出](check_output.txt) · [Physics Commons 校验器更新](https://github.com/OpenRSI-Foundation/physics-commons/issues/263#issuecomment-7456829020)

原始研究、修订和 Lean 形式化使用了高推理强度的 GPT-6.2 Sol 子代理。[研究日志](log.md)

## Reproduce the checks

Physics Commons reads [`submission/Solution.lean`](submission/Solution.lean). The directory contains one standalone source file with the registered theorem `sublinear_frequency_obstruction`. The checked file has SHA-256 `bc97da12fd4321e25707169b8f804f980473a56d507c61a3c9650f716a3e64d3`. With the Lean version in [lean-toolchain](lean-toolchain) available through Elan, reproduce the standalone build from the repository root as follows.

```sh
git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git mathlib-4.35.0
cd mathlib-4.35.0
lake exe cache get
lake env lean ../submission/Solution.lean
```

The public proof reproduces the official `PC005156` namespace as requested by the maintainers. Reviewers with the updated `Challenge.lean` can regenerate the file with `python scripts/build-standalone.py --challenge /path/to/Challenge.lean --output /path/to/Solution.lean`. The comparator workflow uses `lake comparator` with the registered negative theorem and the three allowed axioms. It constructs its challenge from the separately checked definition digest and target statement. [GitHub Actions comparator](.github/workflows/pc005156-negative-comparator.yml) · [Compiler output](check_output.txt) · [Sources](sources.md)

From the repository root, use Python 3.10 or later. Both commands use the standard library. 在仓库根目录运行。两项检查仅使用 Python 标准库。

```sh
python scripts/verify_obstruction.py
python scripts/verify_pulses.py
```

The first script uses exact rational arithmetic for spectral and branch checks on chains through 12 sites and checks Pauli Lie closure through seven sites. The second replays pulse words for three to five sites with 110-digit Decimal arithmetic, checks the time budget, and resolves the nonzero splitting in the full unitary. Use `python scripts/verify_pulses.py --sites 3 --show-word` to print the signed pulses in chronological order.

第一项以有理数精确检查能谱与对数分支，并枚举有限链的 Pauli 李代数。第二项以 110 位十进制精度重放脉冲序列，检查时长预算，并在完整传播子中解析出非零的双态混合。可用上述 `--show-word` 命令输出按时间顺序排列的脉冲。 [精确计算输出](results/obstruction-check.txt) · [脉冲重放输出](results/pulse-check.txt)

The homogeneous-field checks require NumPy. The upper-bound diagnostics also require SciPy. The saved upper-bound run used Python 3.10.9, NumPy 1.23.1, and SciPy 1.11.2. 均匀场检查需要 NumPy，上界数值检查还需要 SciPy。

```sh
python -m pip install numpy scipy
python scripts/verify_homogeneous.py
python scripts/verify_upper.py
```

[Homogeneous-drive check output](results/homogeneous-check.txt) · [Upper-bound diagnostic output](results/upper-check.txt) · [Numerical models and details](notes/upper-log.md)
