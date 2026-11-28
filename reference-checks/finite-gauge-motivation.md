# Finite-gauge motivation for the introduction

## Recommended insertion: three sentences

For a finite group \(G\), the partition function of two-dimensional untwisted Dijkgraaf–Witten theory on a closed surface \(\Sigma\) is the groupoid cardinality of principal \(G\)-bundles, equivalently \(\operatorname{hcard}_1\operatorname{Map}(\Sigma,BG)\). [1] [3] [4] For a finite 2-group \(\mathcal G\), the field space \(X=\operatorname{Map}(\Sigma,B\mathcal G)\) is a π-finite 2-type, and its untwisted homotopy mass is \(\sum_{[f]\in\pi_0X}|\pi_2(X,f)|/|\pi_1(X,f)|\), a 2-type instance of Quinn’s finite-total-homotopy TQFT. [3] [4] [5] Our dependent-sum formula supplies a constructive, checked form of the corresponding finite integration-in-stages identity for a π-finite 2-type base and π-finite groupoid fibers.

Insert after the first introductory description of homotopy cardinality, before Theorem 1, if this application-oriented motivation is wanted. The citation numbers above belong to this note, not the manuscript’s existing numbering. The original Dijkgraaf–Witten article explicitly treats the finite-group partition function in three dimensions; the surface claim is the **two-dimensional** untwisted theory, supported by the all-dimensional construction and its finite crossed-module specialization. Do not call the value on a surface the partition function of the original **three-dimensional** theory: in that theory a surface is assigned a state space. [1] [4]

## Normalization and the field space

Use the homotopy-mass normalization, with no additional Euler-characteristic rescaling or convention that sets the sphere value to one. For a connected closed surface,

\[
Z_G(\Sigma)=\sum_{[P]\in\pi_0\operatorname{Bun}_G(\Sigma)}\frac{1}{|\operatorname{Aut}(P)|}
=\frac{|\operatorname{Hom}(\pi_1\Sigma,G)|}{|G|}
=\operatorname{hcard}_1\operatorname{Map}(\Sigma,BG).
\]

Here the mapping space is the **unbased** homotopy mapping space, equivalent to the bundle groupoid as a homotopy 1-type. For connected \(\Sigma\), a homomorphism \(\rho\) represents a bundle with automorphism group \(C_G(\operatorname{im}\rho)\); orbit–stabilizer converts the sum over conjugacy classes to the displayed normalized sum over all homomorphisms. Consequently \(Z_G(S^2)=1/|G|\), rather than one. For a disconnected surface, use the bundle-groupoid formula or multiply the values of its connected components; a single division by \(|G|\) is not the disconnected formula. [1] [3] [4]

Dijkgraaf–Witten §6.2, equations 6.8–6.10, defines on a connected closed 3-manifold \(M\) the sum \(|G|^{-1}\sum_{\rho}W(\rho)\), with \(W\) coming from a class in \(H^3(BG;U(1))\), and explicitly gives \(Z(S^3)=1/|G|\). At the trivial cocycle \(W=1\), this is exactly the same bundle-groupoid normalization. Their three-dimensional cohomology class must not be used as the twisting class for a two-dimensional surface theory. In dimension \(d\), an ordinary cocycle twist uses \(\alpha\in H^d(BG;U(1))\) and, on a closed oriented \(d\)-manifold, introduces the phase \(\langle f^*\alpha,[M]\rangle\) into the mass sum. Thus plain rational homotopy cardinality is the **untwisted** value; a nontrivial twist is a cocycle-weighted, generally complex-valued sum. [1] [3] [4]

Write \(B\mathcal G\) for the classifying space of a 2-group, not \(B^2\mathcal G\). For a strict model given by a finite crossed module \(\partial:E\to G\), it is a connected 2-type with \(\pi_1=\operatorname{coker}\partial\) and \(\pi_2=\ker\partial\), including the induced action and Postnikov data. A finite weak 2-group may likewise be understood through its π-finite classifying 2-type. The special abelian higher-gauge example is \(B^2A=K(A,2)\), obtained from the crossed module \(A\to 1\); that does not make \(B^2\mathcal G\) the general notation for a 2-group’s target. [3] [4]

The weighting groups are \(\pi_i(\operatorname{Map}(M,B\mathcal G),f)\), **not** merely the groups of the target \(B\mathcal G\). The field space is generally disconnected, so \(|\pi_2|/|\pi_1|\) is the contribution of one field component and must be summed over \([f]\). [3]

## Finiteness and manifold hypotheses

The safe general hypothesis is that the domain has the homotopy type of a **finite CW complex** and the target is π-finite with bounded truncation. Then its unbased homotopy mapping space is π-finite; mapping into a 2-type remains 2-truncated. Faria Martins–Porter’s modern treatment states the finite-CW mapping-space result as Lemma 47, attributed to Quinn, and constructs the TQFT on compact smooth manifolds using their finite CW structures. A finite target alone does not justify a finite field space for an arbitrary infinite CW domain. [4]

For the short insertion, a closed surface is a compact surface without boundary and has finite CW type; connectedness is not needed. The untwisted mass itself does not require orientation. Specifying “closed oriented surface” is also correct and aligns with the usual oriented formulation. Orientation becomes material for the ordinary cocycle evaluation on a fundamental class. For manifolds with boundary, one must specify boundary fields and the appropriate relative field spaces or linear maps; do not present the unrestricted scalar mass as a complete boundary theory. [1] [3] [4]

The directly inspected primary 2-type theorem is Faria Martins–Porter, arXiv:math/0608484v2, Theorem 1.21, equation 8. Its setting is a finite reduced crossed module and a compact triangulated PL manifold, or more generally a finite simplicial complex, with ordered vertices. It identifies Yetter’s invariant with

\[
I_{\mathcal G}(M)=\sum_{[f]\in[M,B\mathcal G]}
\frac{|\pi_2(\operatorname{TOP}(M,B\mathcal G),f)|}
{|\pi_1(\operatorname{TOP}(M,B\mathcal G),f)|}.
\]

Theorem 1.30 in that inspected version extends the alternating-product interpretation to finite CW complexes and finite reduced crossed complexes with only finitely many nontrivial groups. Section 2 explicitly treats cohomological twisting separately. These are version-specific theorem locators; this note does not assume journal pagination preserves every preprint theorem number. [3]

## Cautious factorization interpretation

The proved theorem can be described as **finite path integration in stages** or the **numerical Fubini identity underlying suitable finite-gauge pushforwards**. Given a projection \(E\to B\) whose base is a π-finite 2-type and whose homotopy fibers are π-finite groupoids, it identifies total homotopy mass with fiber mass integrated against the base component weights. This statement uses the established \(n=2\) theorem without questioning it or claiming a generic-\(n\) formalization.

TQFT gluing also requires that restriction to boundary fields is modeled correctly, that gluing produces a homotopy pullback of field spaces, and that the resulting push–pull operators and boundary state spaces are constructed compatibly. The current theorem gives a relevant numerical integration identity, **not** a construction or formal verification of Dijkgraaf–Witten, Yetter, or Quinn TQFT, and not the entire factorization/gluing theorem. Do not claim that arbitrary maps between finite 2-type field spaces satisfy the groupoid-fiber hypothesis: their homotopy fibers can still be 2-types. An application must verify the manuscript’s truncation and finiteness hypotheses. The all-dimensional classical TQFT construction is available in the literature, but does not enlarge the scope of the current checked result. [4]

## Sati–Schreiber: independently verified references

The precise available ∞-local-systems paper is Hisham Sati and Urs Schreiber, *A Global Model Structure for \(\mathbb K\)-Linear \(\infty\)-Local Systems*, arXiv:2604.05671v1, submitted 7 April 2026; its PDF is dated 8 April 2026. Its abstract and §3 place parameterized \(H\mathbb K\)-module spectra and ∞-local systems in a six-functor framework motivated by topological quantum computing. The external monoidal model result is restricted to **base 1-types**; it should not be presented as a monoidal-model theorem for arbitrary 2-type bases. Section 3 explicitly connects complex-linear ∞-local systems to quantization of topological sectors of higher gauge theories. [6] [7]

The corresponding independently available quantization reference is their *Complete Topological Quantization of Higher Gauge Fields*, published as *SciPost Physics Lecture Notes* **127**, 2026, DOI 10.21468/SciPostPhysLectNotes.127. The inspected primary text is arXiv:2512.12431v2, submitted 8 April 2026, whose PDF has the internal date 9 April 2026. Section 2.3, especially equations 148–150, discusses topological quantum state spaces as local systems on mapping-space charge sectors. The publication citation and DOI are recorded on arXiv; the SciPost page itself was protected by an anti-bot gate. [8] [9]

These papers support an optional contextual sentence: “Higher gauge fields and their quantization also motivate the study of mapping-space homotopy types and linear ∞-local systems.” They do **not** by themselves support a claim that the present rational dependent-sum theorem establishes their quantization program. They are not needed in the compact finite-gauge paragraph. No exact identification with an earlier book, “Chapter 6,” or an unavailable book passage has been established; do not manufacture one.

## Ready bibliography

**Dijkgraaf–Witten.** Robbert Dijkgraaf and Edward Witten. Topological gauge theories and group cohomology. *Communications in Mathematical Physics* **129**(2), 393–429, 1990. DOI: [10.1007/BF02096988](https://doi.org/10.1007/BF02096988). Original preprint inspected, §6.2, equations 6.8–6.10; publication metadata checked against Princeton’s institutional record. [1] [2]

**Finite 2-group primary source.** João Faria Martins and Timothy Porter. On Yetter’s Invariant and an Extension of the Dijkgraaf-Witten Invariant to Categorical Groups. *Theory and Applications of Categories* **18**, no. 4, 118–150, 2007. [Official journal record](https://www.tac.mta.ca/tac/volumes/18/4/18-04abs.html). Inspected preprint: arXiv:math/0608484v2, 21 December 2006. No journal DOI was verified; use the journal URL rather than inventing one. [3] [10]

**Quinn.** Frank Quinn. Lectures on axiomatic topological quantum field theory. In Daniel S. Freed and Karen K. Uhlenbeck, editors, *Geometry and Quantum Field Theory*, *IAS/Park City Mathematics Series*, vol. 1, pp. **323–453**. American Mathematical Society, Providence, RI, 1995. DOI: [10.1090/pcms/001/05](https://doi.org/10.1090/pcms/001/05). The AMS chapter page and Crossref metadata agree on 323–453; older INSPIRE metadata and some citations give 325–453. Prefer the publisher/DOI pagination. The original chapter PDF required login and was **not** inspected; attribution to Lecture 4 and the finite-total-homotopy formula is verified through Faria Martins–Porter’s primary reconstruction, not a fabricated quotation from Quinn. [4] [5] [11]

**Accessible primary reconstruction of Quinn.** João Faria Martins and Timothy Porter. *A categorification of Quinn’s finite total homotopy TQFT with application to TQFTs and once-extended TQFTs derived from strict omega-groupoids*. arXiv:2301.02491v2, 29 May 2025; first posted 6 January 2023. DOI: [10.48550/arXiv.2301.02491](https://doi.org/10.48550/arXiv.2301.02491). Relevant locators: Definition 13, Lemma 47, §1.3, and §3.7.3. No journal publication was claimed on the inspected arXiv record. [4] [12]

**Sati–Schreiber local systems.** Hisham Sati and Urs Schreiber. *A Global Model Structure for \(\mathbb K\)-Linear \(\infty\)-Local Systems*. arXiv:2604.05671v1, 7 April 2026. DOI: [10.48550/arXiv.2604.05671](https://doi.org/10.48550/arXiv.2604.05671). This is the separately posted local-systems text, formerly the second half of arXiv:2309.07245v2, according to its arXiv metadata. [6] [7]

**Sati–Schreiber quantization.** Hisham Sati and Urs Schreiber. Complete Topological Quantization of Higher Gauge Fields. *SciPost Physics Lecture Notes* **127**, 2026. DOI: [10.21468/SciPostPhysLectNotes.127](https://doi.org/10.21468/SciPostPhysLectNotes.127). Inspected preprint: arXiv:2512.12431v2, 8 April 2026; first posted 13 December 2025. [8] [9]

## Preserved primary sources

Full extracted primary texts and Quinn’s DOI-registry metadata are saved in `/home/ubuntu/higher-fubini-paper/reviews/finite-gauge-primary-sources-2026-11-27/`. Publicly retrievable PDFs are saved there too; Quinn’s original chapter is not represented as a retrieved PDF. The manuscript and proof files were left untouched.

## References

[1]: https://math.ucr.edu/home/baez/qg-winter2005/group.pdf "Dijkgraaf and Witten, original full-text preprint, Topological Gauge Theories and Group Cohomology"
[2]: https://collaborate.princeton.edu/en/publications/topological-gauge-theories-and-group-cohomology/ "Princeton institutional publication metadata for Dijkgraaf and Witten"
[3]: https://arxiv.org/html/math/0608484v2 "Faria Martins and Porter, categorical-group invariant, primary full text version 2"
[4]: https://arxiv.org/html/2301.02491v2 "Faria Martins and Porter, primary reconstruction and categorification of Quinn TQFT, version 2"
[5]: https://doi.org/10.1090/pcms/001/05 "AMS publisher record for Quinn, Lectures on axiomatic topological quantum field theory"
[6]: https://arxiv.org/abs/2604.05671v1 "Sati and Schreiber, local-systems preprint metadata, version 1"
[7]: https://arxiv.org/pdf/2604.05671v1 "Sati and Schreiber, local-systems primary PDF, version 1"
[8]: https://arxiv.org/abs/2512.12431 "Sati and Schreiber, quantization metadata, journal citation and published DOI"
[9]: https://arxiv.org/pdf/2512.12431v2 "Sati and Schreiber, quantization primary PDF, version 2"
[10]: https://www.tac.mta.ca/tac/volumes/18/4/18-04abs.html "Official journal metadata for the finite categorical-group invariant"
[11]: https://api.crossref.org/works/10.1090/pcms/001/05 "Crossref DOI-registry metadata for Quinn's original chapter"
[12]: https://arxiv.org/abs/2301.02491v2 "Faria Martins and Porter, reconstruction preprint metadata, version 2"
