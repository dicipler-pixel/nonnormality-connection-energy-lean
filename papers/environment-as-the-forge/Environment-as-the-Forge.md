---
title: "The Environment as the Forge"
subtitle: "Operator Memory, Material Geometry, and Natural Solar Loading"
author: "Jeromie Beasley"
date: "28 December 2026 — preprint v0.1"
geometry: margin=1in
fontsize: 11pt
---

# Abstract

A material can retain information that neither its present intensity nor a pair of quadratic operator energies identifies. We distinguish three things: a static hidden circulation, a record actually written by a history of loading, and energy available to do work. They are not interchangeable. We connect the two-book identities of *Non-Normality Is Connection Energy*, the predictive quotient of *Dirac Time*, the ordered intermediate-state readings of VOTKP, and the material geometry of the Band-Edge Rectification Test. We give a reproducible three-site static-loop example and a two-site write/read model in which reversing prescribed field histories leaves zero fields but changes a later weak-probe response. We obtain a second, spectroscopic construction: two paths between the same lead-ion endpoints have equal total energy and opposite ordered turns. Neither construction demonstrates a fabricated memory device.

The proposed application is to choose the natural environment as part of the material-making process, rather than force every condition to be reproduced in an ordinary laboratory. In particular we compare solar illumination, magnetic and particle loading, and gravitational gradients as functions of position. At ten solar radii the ideal incident irradiance is approximately 629 kW/m²; this is not the pressure or temperature of the solar interior. A testable program is to select a location, orientation, material, and loading history jointly, then ask what signed and ordered information survives removal of the drive. Three predictions and their negative controls separate exact model results from hypotheses and measurements still needed.

**Status.** Mathematical preprint and research program. The algebra below is proved directly; the cited prior Lean repositories report formal verification of their own statements, not new machine certification of this entire manuscript. The finite examples are models. No new physical measurement, unperformed solar time-series calculation, perpetual energy, violation of exclusion, or established gravitational forging mechanism is claimed.

# 1. The two books and the missing reading

Let $G=(V,E)$ be a finite simple graph. On each vertex put a Hermitian block $D_i\in\mathbb{C}^{r\times r}$. Let $D=\operatorname{diag}(D_i)$, $A^\dagger=-A$, $A_{ij}=0$ off edges and $A_{ij}$ unitary on edges. Set $H=D+A$ with $H^\dagger=D-A$ and $U_{ij}(X)=A_{ij}XA_{ij}^\dagger$. All norms are Frobenius norms. The two books are

$$
 \mathcal E^-=\frac18\|[H,H^\dagger]\|_F^2
 =\sum_{\{i,j\}\in E}\|D_i-U_{ij}(D_j)\|_F^2,
$$
$$
 \mathcal E^+=\frac18\|H^2-(H^\dagger)^2\|_F^2
 =\sum_{\{i,j\}\in E}\|D_i+U_{ij}(D_j)\|_F^2.
$$

**Proof.** Expansion gives $[H,H^\dagger]=2(AD-DA)$ and $H^2-(H^\dagger)^2=2(DA+AD)$. On an oriented edge,
$$
 D_iA_{ij}\pm A_{ij}D_j=(D_i\pm U_{ij}(D_j))A_{ij}.
$$
Right multiplication by a unitary preserves the norm, and the two orientations contribute equally. The factor $4/8$ cancels double counting. For $X=DA$, $X^\dagger=-AD$, so the two energies are twice the squared norms of the Hermitian and skew-Hermitian parts of $X$, respectively. The parallelogram identity gives
$$
 \mathcal E^-+\mathcal E^+=2\sum_i \deg(i)\|D_i\|_F^2=2\|DA\|_F^2,
$$
$$
 \mathcal E^--\mathcal E^+=2\operatorname{Re}\operatorname{Tr}(X^2)
 =-4\sum_{\{i,j\}\in E}\operatorname{Tr}(D_iU_{ij}(D_j)).
$$
The difference follows either by expanding the squares edgewise or the two parts of $X$. In particular $H$ is normal exactly when $D$ is parallel; $H^2$ is Hermitian exactly when $D_i=-U_{ij}(D_j)$ on every edge. Transporting around a closed walk gives the holonomy-fixed and parity-twisted holonomy-fixed conditions, respectively. Both books zero force $D_i=0$ at every non-isolated vertex, not merely at an odd loop. Conversely an odd walk only forces its anti-parallel field to vanish if the relevant holonomy commutes with that field. A bipartite sign flip exchanges the books. These are the identities in [1]; named declarations include $\mathtt{norm\_sq\_selfCommutator\_div\_eight}$, $\mathtt{isStarNormal\_iff\_isParallel}$ and the opposite-energy identity, with the same hypotheses.

A scalar edge phase is absent from $U_{ij}$, yet oriented products around loops can depend on it. For instance a triangle Hermitian hopping matrix $K$ with zero diagonal and unit edge moduli has $\operatorname{Tr}(K^3)=6\cos\Phi$, where $\Phi=\arg(K_{12}K_{23}K_{31})$. This follows by enumerating its six oriented length-three closed walks. The characteristic polynomial is $x^3-3x-2\cos\Phi$, directly by the determinant expansion. The books therefore need not detect this cubic coefficient, much less the signed phase. A phase reversed at fixed local blocks can leave both books and the entire spectrum unchanged. The signed geometry needs its own readout.

# 2. What a later observation can retain

Following [2], let $L$ be a linear continuation on a finite-dimensional state space $V$, with observation $R$. Define
$$
 N_\infty=\{v:RL^kv=0\ \text{for every }k\ge0\}.
$$
Then $N_\infty$ is an invariant subspace. Equality of all future observations is exactly equality modulo $N_\infty$; consequently $V/N_\infty$ is the minimal linear quotient for that declared observation. By Cayley–Hamilton, $N_\infty$ is already the kernel of the matrix stacking $R,RL,\ldots,RL^{d-1}$, where $d=\dim V$. Its quotient dimension is the rank of that matrix. For a record on a connected walk graph with inverse walks, an endpoint potential for additive records exists when every loop sum vanishes: fix a basepoint and define the potential by integrating along a path; the loop condition makes it independent of the path. The converse follows by telescoping. The signed closed path must not be confused with the present marginal.

**Fixed linear null.** Let $\dot z=Hz+Bu$, $y=Cz+Ju$, with all maps fixed. The incremental response to a probe $p$ is $y[u+p]-y[u]=y[p]-y[0]$ by linear superposition, even before ringdown. Equality here is at the coherent amplitude level; subtracting measured powers need not cancel interference. For a finite-dimensional strictly asymptotically stable $H$, the write-only field also decays to zero. Passivity alone does not guarantee strict decay: lossless modes can persist, and near-marginal modes can decay slowly. The predictive quotient is a structural quotient and does not change merely because a state amplitude decays. Therefore a preparation-dependent *incremental* probe after removal of the entire earlier field in a fixed linear model cannot be inferred from passivity or a static loop phase. It requires a change in the state-dependent continuation/readout, or violation of some fixed-model assumptions. An auxiliary slow material variable is one candidate, not a theorem that it must have an activation barrier or be of a particular microscopic kind.

**Energy ledger.** Record incident and absorbed input, storage, output, dissipation, heat flow, and external biases or environmental power separately. Non-normality alone neither guarantees transient amplification of a specified signal nor recoverable stored energy. A retained record need not supply energy. In a power-normalized passive scattering model $\|S\|\leq 1$; this is not a bound on every internal resolvent.

# 3. Three-site loop: a static control, not a written memory

Use $H=-\Gamma-iK$, $\Gamma=\operatorname{diag}(1,2,3)$, with Hermitian $K$ having $K_{12}=K_{23}=1,\ K_{31}=i$ and zero diagonal. Its opposite circulation is $K^\mathsf{T}$. For the scalar unit-edge books
$$
 \mathcal E^-=1+1+4=6,\qquad \mathcal E^+=9+25+16=50.
$$
The two generators are transposes, hence isospectral. At zero detuning the internal resolvent is
$$
 R=(\Gamma+iK)^{-1},\quad
 M=\begin{pmatrix}1&i&1\\ i&2&i\\ -1&i&3\end{pmatrix}.
$$
Expansion gives $\det M=12$, cofactors $C_{12}=-4i,\ C_{21}=-2i$, hence $R_{21}=-i/3,\ R_{12}=-i/6$. The directional contrast $|R_{21}|^2-|R_{12}|^2=1/12$ reverses under transpose. Energy in the undriven fields satisfies
$$
 \frac{d}{dt}\|z\|^2=z^\dagger(H^\dagger+H)z=-2z^\dagger\Gamma z<0
$$
for any nonzero state. There is no gain. With $\Gamma=I$, the same $K$ gives a normal generator; the determinant is 4 and the corresponding entries are $-i/2$ and zero, squared contrast $1/4$. Static directional contrast is thus not proof of non-normality, memory, or power generation. The loop-cut control is exact: on a tree, choose vertex phases recursively from a root so each remaining hopping edge is real. Gauge-invariant loop phase disappears. These are internal model amplitudes, not calibrated scattering coefficients of a fabricated material.

# 4. A connection that remembers the order of loading

This example uses the existing two-site connection-work model, with dimensionless model time and amplitude. The write channels are **prescribed field trajectories**; the two external controls needed to realize them need not be identical voltage or energy pulses. Let $0\leq w\leq 1$ and project the update at the endpoints of this interval:
$$
 \dot w=\operatorname{Re}(\bar z_1z_2)-0.28r^{1.1},
 \qquad |z_1|=|z_2|=r.
$$
Start $w=.01$; for each write use a triangular $r(t)$ rising linearly from zero to one and returning to zero in time $0.1$. A matched pulse $M$ sets $z_1=z_2=r$; an opposed pulse $O$ sets $z_1=-z_2=r$. Both individual magnitudes agree across histories. The integrals are
$$
 \int r^2dt=1/30,\qquad 0.28\int r^{1.1}dt=1/75.
$$
The unprojected matched increment is $1/50$; the opposed increment is $-7/150$. Matched then opposed therefore reaches the lower endpoint zero. Opposed then matched first reaches zero and remains there during the initial negative portion of the matched update. Let $r_* = .28^{1/.9}$. The negative increment discarded at the beginning of that matched pulse has magnitude
$$
 \delta=.05\left(\frac{.28 r_*^{2.1}}{2.1}-\frac{r_*^3}{3}\right).
$$
The matched pulse next grows the record, giving
$$
 w_{MO}=0,\qquad w_{OM}=.02+\delta=.0201025806394875.
$$
The upper endpoint is never reached. The negative update near the end of a matched pulse cannot reach zero because the prior positive increment exceeds it. Both histories have identically zero final fields; with endpoint/shared cooling $r=0$ also gives zero change of $w$.

For a weak site-1 impulse, use the dark dynamics of the existing graph:
$$
 \dot z=-.15z-.08w
 \begin{pmatrix}1&-1\\-1&1\end{pmatrix}z.
$$
To first order in probe amplitude $\epsilon$, the weight is frozen: on a fixed observation interval, changes in weight are $O(\epsilon^{1.1})+O(\epsilon^2)$ under the corresponding small-field intensity law. Diagonalizing into the symmetric and antisymmetric directions gives the site-2 impulse response per unit amplitude
$$
 h_{21}(t)=\frac{e^{-\alpha t}-e^{-\beta t}}{2},
 \quad \alpha=.15,\quad \beta=.15+.16w.
$$
For $w_{MO}$ it vanishes. For $w_{OM}$, the maximum occurs at
$$
 t_*=\frac{\log(\beta/\alpha)}{\beta-\alpha}\approx6.59619643,\qquad
 h_{21}(t_*)\approx.00390240872.
$$
Different future readings, same dark fields. This is **an exact model construction**, not a measured metamaterial, and it is reciprocal: it does not implement signed holonomy. The retained weight changes a later response; no energy store has been assigned to that weight. With fixed rather than field-dependent cooling the dark record can be erased. The interior exchange control in the earlier connection-work model leaves every final state equal while the work bill differs by $16/625$; a different bill alone is not evidence of readable memory. The boundary example and fixed-linear null are included to prevent that confusion. Replay code accompanying this manuscript evaluates the stated expressions rather than claiming a physical calibration.

# 5. Ordered energy paths: what the middle retains

VOTKP [3] distinguishes ordered changes, absolute levels, and orientation rather than compressing a sequence to a single endpoint ratio. Here is a precise application to state dependence, using compiled lead-ion data [4,5]. Let the energies for sequential ground-state removals from $\mathrm{Pb}^{3+}$ through $\mathrm{Pb}^{4+}$ to $\mathrm{Pb}^{5+}$ be $a=42.33256\pm.00010$ eV and $b=68.8\pm.5$ eV, the latter a semiempirical compilation value. Instead use an intermediate $\mathrm{Pb}^{4+}$ level at excitation $\Delta$, retaining the same initial and final ground states. Energy differences give exactly
$$
 a'=a+\Delta,\quad b'=b-\Delta,\quad a'+b'=a+b.
$$
Consequently $b'/a'=(b-\Delta)/(a+\Delta)$ decreases strictly with $\Delta$ for positive intermediate steps. It crosses $3/2$ at $(2b-3a)/5=2.120464$ eV and crosses one at $(b-a)/2=13.23372$ eV. Using the first listed observed excited level in the Pb V comparison of [5], $1.00941$ Rydberg or approximately $13.73372$ eV, the ordered pair changes from
$$
 (42.33256,68.8)\quad\text{to}\quad(56.06628,55.06628)\ \mathrm{eV}.
$$
The ratio changes from approximately $1.62523$ to $.98216$ and the total is $111.13256$ eV in both cases. Over the four corners of the stated $a,b$ uncertainty rectangle the largest crossing threshold for unity is $13.48377$ eV. The proposed excited state lies above it; the order reversal is robust **conditional on its printed excitation value**. This is a path comparison from spectroscopy tables, not a demonstrated sequential excitation experiment or a proof of selection-rule access to that level. Excitation uncertainties and actual populations must be established independently. The original ground-state classifier retains its own scope. The useful relation is that equal total energy does not imply equal ordered costs when the intermediate state changes.

# 6. Material geometry, optics and gravity

Our band-edge work [6] investigated a 600-scatterer gyromorph arrangement, including random and triangular controls. Reported inside-gap polarization weights .193, .215 and .229 are dimensionless calculation outputs, not measured A/W responsivities. Original exact coordinates and independent regeneration of those simulations are not included in this release. The subsequent Gen-1 design is a separate candidate silicon-hole platform, not a fabricated device or established memory mechanism. Its film-only absorption closure and matched geometric controls should be retained. Optical-sheet identifiability in *What the Turn Keeps* is explicitly restricted to its stated sheet model and measurement hypotheses; a half-power threshold is not a general theorem about all media.

The gravity work [7,8] motivates tracking geometry, direction, and the record under changing load. Finite generator trace/metric comparisons, signed curvature probes and related models are distinct from a physical proof of nonlinear Einstein evolution. We make no inference from the optical example to spacetime curvature. For a freely falling laboratory, the leading local gravitational effect relevant to extended material is a tidal gradient, not a uniform acceleration imagined as pressure. If an orbit is chosen, its orientation and environment history can change the external fields without a laboratory apparatus having to generate all of them. Whether this improves a manufacturing process is a physical economics and materials question. The retained record, not a presumed new force, is the proposed readout.

# 7. The natural environment as part of the forge

Let $r$ be heliocentric distance. For illustrative spherical solar irradiance, Newtonian gravity, and blackbody radiative balance, take $F_1=1361\ \mathrm{W/m^2}$ at $1$ AU, $R_\odot=6.957\times10^8\ \mathrm{m}$, $GM_\odot=1.32712440018\times10^{20}\ \mathrm{m^3/s^2}$. The incoming irradiance $F=F_1(\mathrm{AU}/r)^2$, ideal absorbed light pressure $F/c$, gravitational acceleration $g=GM_\odot/r^2$, and radial tidal magnitude per unit length $2GM_\odot/r^3$ have different meanings and scalings. For unit absorptivity and emissivity the ideal temperature of a uniformly radiating sphere is $(F/4\sigma)^{1/4}$, and that of a one-sided face normal to the Sun is $(F/\sigma)^{1/4}$.

| Distance | Incident W/m² | Ideal sphere K | One face K | Radial tide per metre, s$^{-2}$ |
|:---|---:|---:|---:|---:|
| 1 AU | 1,361 | 278 | 394 | $7.93\times10^{-14}$ |
| 30 solar radii | 69,923 | 745 | 1,054 | $2.92\times10^{-11}$ |
| 10 solar radii | 629,310 | 1,291 | 1,825 | $7.88\times10^{-10}$ |

The model assumes no shield, conduction, active cooling, reflection, spectral dependence or radiation degradation. At ten solar radii absorbed light pressure is about 0.00210 Pa, and the uniform gravitational acceleration is 2.742 m/s²; the radial acceleration difference across a free-falling one-metre baseline is only about $7.88\times10^{-10}$ m/s². A solid in orbit does not experience the uniform solar acceleration as static compressive loading. [9,10] give source constants and entry points for measured solar conditions. The values do not represent the high-pressure solar interior.

For an **illustrative input box, not a time-matched Parker Solar Probe measurement**, take proton density $n=10^8$ to $10^9\ \mathrm{m^{-3}}$, magnetic magnitude $B=10^{-8}$ to $10^{-7}\ \mathrm{T}$, relative flow speed $v=3\times10^5\ \mathrm{m/s}$, temperature of order $10^5$ K. The proton flux is $nv=3\times10^{13}$ to $3\times10^{14}\ \mathrm{m^{-2}s^{-1}}$; incident cold proton bulk kinetic flux is $nm_p v^3/2=.00226$ to $.02258\ \mathrm{W/m^2}$. A perpendicular ideal-MHD flow gives a magnetic Poynting magnitude $vB^2/\mu_0=.0000239$ to $.00239\ \mathrm{W/m^2}$, depending on field and orientation. These are simple model components, not upper bounds on **total** deposited energy: solar radiation, electron/ion thermal and suprathermal distributions, turbulent electromagnetic fluxes, secondary particle interactions and sample bias can matter independently. Sample temperature is not plasma temperature. Radiation dominates this illustrative energy budget near 30 solar radii. In actual analysis use spacecraft/sample-relative velocity and properly time-aligned measured fields, plasma distributions, energetic particles, ephemeris, and instrument quality flags; avoid unsupported radial exponents.

The design question is now an optimization over both material and environment: choose position, orientation, exposure duration, shielding and thermal boundary conditions, with the intended retained observable as objective. Compare matched near-Earth light concentrators and plasma exposures at equal absorbed dose, temperature and bias. Do not presume the orbit has unique benefits; test them. Count the entire cost of orbit insertion, cooling, shielding, power and return/transport. This publication freezes a baseline calculation, not a mission proposal or a demonstrated process.

# 8. Predictions, decisive controls and failure conditions

**P1 — fixed linear null (exact under assumptions).** For identical weak incremental probes, a fixed linear input-output operator has exactly equal amplitude-level incremental response for any earlier preparation. After full ringdown, the direct signals also agree. A coherent write-only measurement and subtraction tests the incremental prediction; verify the actual fields and use a lossless-mode/slow-ringdown control. A reproducible incremental difference rejects the fixed model or the measurement assumptions, not linear superposition itself. Pre-register the observation window, sensitivity, thermal and contact controls.

**P2 — history-dependent probe (exact model; physical hypothesis).** In the two-site model of §4 the matched/opposed and opposed/matched write sequences from the same reset predict peak normalized cross-site responses 0 and .00390240872. Use a fixed delay, measure the internal state, and compare amplitude as well as power. Run order reversal, dark erasure, fixed cooling, equal full endpoint, and matched external input controls. A material implementation must establish that an independently measured retained variable governs the probe. A stronger future hybrid hypothesis is that an update depends on both a two-book threshold and an oriented loop phase. For example an explicitly prescribed bounded slow state $s$ with $\dot s=\eta f(\mathcal E^-)\sin\Phi-\gamma s$ during writing, small nonzero $\gamma$ in darkness, and an affine probe shift $k s$, has odd response under phase reversal from a common zero reset with the same even weight and same damping. This follows by integrating the linear scalar equation; it is a chosen constitutive law, **not** a prediction of the two-book theorem alone. A laboratory analogue fails if the sign-specific written response is absent after calibration and ringdown, if equal full endpoints still yield a difference under the fixed readout model, or if a loop-cut/thermal control reproduces it. Match actual external pulse energy where possible; record failures.

**P3 — environment as forge (forward research goal).** For the specified baseline, irradiance changes by a factor of nine from 30 to 10 solar radii, ideal equilibrium temperatures by $\sqrt{3}$, and radial tides by 27. These ratios are frozen geometric predictions under the simple model. Compare actual samples against a laboratory baseline with matched incident spectrum and absorbed dose. A claimed environment-specific memory or structural advantage is unsupported if the matched laboratory controls duplicate it, if its alleged dependence on tidal rather than electromagnetic loading vanishes, or if the complete energy ledger removes the advantage. Kinetic/magnetic input components above are predictions only for the stated box; measured total dose cannot be judged against those components alone. True PSP time-series exposure maps, device response and energy budgets are outstanding.

# 9. What still has to be done

1. Recover original gyromorph coordinates, and replay exactly the original scatterer calculations; do not replace them with unrelated simulated geometry.
2. Measure time-resolved same-shot field and material readouts, reset, reversal and loop-cut controls. Test whether the signed relationship survives when fields are gone; separate residual energy from readable state.
3. Obtain and analyze matched Parker Solar Probe FIELDS, SWEAP, ISOIS and orbit data with explicit time intervals. Freeze a material-dependent model, then test on separate intervals.
4. Determine whether the spectroscopy path can be prepared and observed experimentally. Preserve all competing channels and measurement uncertainties.
5. Check specific optical and gravity claims against their original hypotheses, including nonlinear evolution, and verify independently the formal statements used here. No official comparator or laboratory certification of this new manuscript is asserted.

The objective is a map of controlled histories and their consequences: the starting material, its changing environment, the routes that separate and meet, and the observable that survives. The mathematical controls allow this question to be asked without equating hidden geometry with stored power.

# References

1. J. Beasley, *Non-Normality Is Connection Energy*, v15, 2026. [DOI](https://doi.org/10.5281/zenodo.23787997); [formalization](https://github.com/dicipler-pixel/nonnormality-connection-energy-lean).
2. J. Beasley, *The Dirac Time of the Gigantefermion*, v3.0.1, 2026. [DOI](https://doi.org/10.5281/zenodo.22979186).
3. J. Beasley, *VOTKP: The Vector of Traits Kept under Peeling*, v2.9, 2026. [DOI](https://doi.org/10.5281/zenodo.23340757).
4. NIST Atomic Spectra Database, [Pb ionization energies](https://physics.nist.gov/cgi-bin/ASD/ie.pl?biblio=on&e_out=0&format=0&shells_out=on&sp_name_out=on&spectra=Pb&unc_out=on&units=1).
5. Dougan et al., 2025, [preprint Table 4](https://arxiv.org/pdf/2510.14519); [published version](https://academic.oup.com/mnras/article/544/4/4353/8322414). Excitation levels and compiled threshold values serve as inputs, not newly measured sequential transitions.
6. J. Beasley, *Band-Edge Rectification Test*, 2026. [DOI](https://doi.org/10.5281/zenodo.23351688).
7. J. Beasley, *The Ledger Outlives the Metric*, 2026. [DOI](https://doi.org/10.5281/zenodo.22959910).
8. J. Beasley, related solar-interface and spectral-stress research. [Solar work](https://doi.org/10.5281/zenodo.22013524); [spectral stress](https://doi.org/10.5281/zenodo.21855787).
9. NASA, [Earth fact sheet](https://nssdc.gsfc.nasa.gov/planetary/factsheet/earthfact.html), [solar constants](https://radiojove.gsfc.nasa.gov/education/sun/basics/material/sunfacts.htm).
10. NASA, [Parker Solar Probe closest approach report](https://science.nasa.gov/blogs/parker-solar-probe/2024/12/27/nasas-parker-solar-probe-reports-successful-closest-approach-to-sun/) and [SPDF data directory](https://cdaweb.gsfc.nasa.gov/pub/data/psp/00readme.html).
11. J. Beasley, related electrical and material geometry work: [Universal Projector Geometry](https://doi.org/10.5281/zenodo.23002919), [IQGT](https://doi.org/10.5281/zenodo.23351266), [Light](https://doi.org/10.5281/zenodo.23043570), [Price of a Direction](https://doi.org/10.5281/zenodo.21918464), [Two Trees in One Ball](https://doi.org/10.5281/zenodo.23847114). These are research context, not substitute evidence for P1–P3.

**Disclosure.** The research direction, source papers and models are Jeromie Beasley's; the manuscript was assembled and checked with AI assistance, including Grok and ChatGPT. The newly assembled text and replay are preliminary; no fresh Lean kernel replay or external peer review of this manuscript is claimed.
