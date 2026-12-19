# Beacon × Finite Closure — Mathematical Foundations of Assurance Economics

[![Verify Lean proofs](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/actions/workflows/verify.yml)

**AI Assurance, Inc. / 株式会社AIアシュアランス**

**Reducing the work required to sustain assurance — without sacrificing justified decisions, legitimate freedom of action, or responsibility continuity.**

As AI-enabled systems grow and operating conditions change, the cost of assurance is not just the cost of running a verifier. Organizations must decide what to observe, which technical settings are necessary, which previous results remain valid, and which responsibilities must be carried forward. Repeating this work unnecessarily can make otherwise rigorous assurance difficult to sustain.

This repository studies the mathematical conditions under which that work can be reduced. It is the third part of the Beacon × finite closure research framework, following its [finite-assurance foundations](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations) and [responsibility foundations](https://github.com/GhostDriftTheory/responsibility-os-foundations).

The central question is:

> **As complexity, experience and environmental change accumulate, which distinctions must an organization preserve to retain its required assurance and legitimate choices, and which observations, settings and repeated work can it safely avoid?**

The objective is not to make every decision automatically, to guarantee every possible AI behavior, or to minimize cost by weakening a requirement. It is to make responsible operation economically sustainable under explicitly declared conditions.

**Core theory: one Lean source · 208 explicit theorem declarations · eight core files · no external Lake packages or Python dependency.**

**Executable research companion — [Independent Assurance Asset Verification](#32-from-formal-assurance-to-independently-checkable-assets).** A formally justified result can become an assurance asset: another verifier can check whether it still applies under its current evidence, requirements and authority.

**New research extension — [Exact Revalidation and Assurance Asset Performance](#33-exact-revalidation-and-assurance-asset-performance).** The next step is not merely to avoid repeating certification, but to prove which computation can be removed while preserving current applicability, qualified verdicts and the modeled responsibility lifecycle.

[Mathematical report (日本語)](research_report.md) · [Formal proofs](AssuranceEconomics.lean) · [Verification](#6-verification-and-reproduction) · [CoffeeBench economic break-even analysis](#51-coffeebench-empirical-conditions-for-economic-advantage) · [Executable asset verifier](examples/asset-lifecycle/AssetLifecycleVerifier.lean) · [Performance study](examples/asset-lifecycle/performance/)

## 1. Five economic principles

The following principles describe the wider research program and the economic mechanisms formalized in this release. Each benefit is conditional, not an empirical claim about all implementations.

| Principle | Economic rationale | Mathematical condition |
|---|---|---|
| **Stable judgment origin** | Avoid rebuilding the underlying judgment framework merely because operating conditions change. | Keep the subject's foundational purpose distinct from current rules, models and evidence. Re-evaluate changed premises; preserve the sources of outstanding duties. |
| **Accumulated judgment capability** | Use experience as an asset: establish more justified decisions, particularly refutations of unsuitable options, rather than repeatedly considering them from scratch. | Sound, consistent evidence addition preserves established acceptance and refutation within fixed semantics. Withdrawal or changed requirements may require new evaluation. |
| **Complexity absorption** | Prevent growth in the underlying system from automatically becoming growth in the information that must be managed for assurance. | A smaller representation must preserve the required future answers and permit exact updates under the declared events. Cost preservation requires additional conditions. |
| **Goal-derived configuration** (operational intuitiveness) | Let authorized decision makers specify the purpose, legitimate choices and trade-offs, instead of independently tuning every technical parameter. | Derive sufficient observation and configuration conditions; select lawful settings within the checked candidate space. Retain the policy distinctions that affect legitimate outcomes. |
| **Cross-assurance economics** | Enable reuse of relevant mathematical work across AI assurance, system safety and cyber assurance, while retaining the independent requirements of each. | Match the relevant numerical and relational premises, preserve the evidence semantics, and maintain current independent gates and responsibility records. Sharing a proof does not merge distinct guarantees. |

The two central mechanisms are **complexity absorption** and **goal-derived configuration**. The former limits the information needed to answer the declared questions; the latter separates decisions that genuinely require authority or value judgments from technical conditions that can be derived mathematically.

For example, when a guarantee determines the observation precision needed, a user need not choose that precision as an independent policy parameter. But a mathematical pass cannot supply authorization, execution evidence or proof of the intended effect. The goal is to reduce avoidable work, not responsibility.

## 2. Machine-checked economic results

The following results belong to the **published Lean source**, not to the larger private research experiments. The costs are explicitly assigned model units, not measured currency, CPU time or staff effort.

| Economic mechanism | Exact result | What the result means |
|---|---|---|
| Goal-derived observation precision | **Error ≤ 1/3** still permits exact input-code identification in the declared rational dynamics. | A specified assurance threshold can be decided without demanding exact measurement. |
| Complexity absorption | **7 nonempty code sets → 6 endpoint states**, exactly, for the restricted future-query and update model. | Different internal information states need not be managed separately when the permitted future answers cannot distinguish them. |
| Adaptive observation (declared model) | Optimal fixed selection: **6**; optimal adaptive selection: **32/7** (model cost units). | Adaptive acquisition can lower cost without changing the required answers. Any system with the same observation and adaptive capabilities can attain the same optimum. |
| Evidence lifetime (declared model) | Three short-certificate purchases: **6**; one long certificate: **4** (model cost units, three reviews). | A longer certified lifetime can lower cumulative cost under the declared validity and pricing assumptions, regardless of the implementing framework. |
| Certified reuse | `16 + 3T < 12T` if and only if the number of uses `T ≥ 2`. | Construction and maintenance costs can be amortized, but reuse can be the more expensive choice for a single use. |

### 2.1 From a numerical guarantee to a sufficient observation

Consider the two matrices derived from the public Beacon model:

$$
T_j=\frac{1}{9600}\begin{pmatrix}1200+j&-1\\-1&1200+j\end{pmatrix},\qquad j\in\{0,1\}.
$$

Starting at zero, each step uses either matrix and an input $k_t e_0$ with $k_t\in\{0,1,2\}$. The signed dynamics give the latest-input residual bound $0\le x_{t+1,0}-k_t\le R$, where $R=8406/29393$. With rational measurement error $|e|\le1/3$, a report for code $k$ belongs to $[k-1/3,\ k+R+1/3]$. Since $R+2/3<1$, neighboring report bands are disjoint.

For the declared thresholds $q+1/2$ with $q\in\{0,1\}$, identifying the latest input also identifies whether the two-coordinate infinity-norm bound is satisfied. Both existence and uniqueness of the decoded code are proved. The proof is by a trajectory invariant over arbitrary finite time, not just a numerical sample.

**The assurance requirement determines the necessary distinction; the observation is selected to preserve it.** A lower-priced observation is beneficial if it meets that requirement, but the theorem does not establish sensor prices or an improvement over every other numerical method.

See `Numeric.trajectory_invariant`, `Numeric.trajectory_rescaled_report_decodes` and `Numeric.trajectory_report_threshold_iff`.

### 2.2 An exact optimal acquisition cost, not just a heuristic

In the seven-world model, $(b,a,c)\in\{0,1\}^3$ and $b+a+c\le2$. The required answers are whether the total input, AI difference and external-intervention difference are zero. The model offers five observations at fixed synthetic prices and assumes a uniform prior.

| Strategy | Minimum expected acquisition cost |
|---|---:|
| Choose a fixed sufficient observation set before any results are known | 6 |
| Choose observations adaptively after earlier results | $32/7$ |

Observing $a$ and $c$ costs 4. Only when both are zero does the remaining answer require $b$, which occurs in two of the seven worlds. The expected cost is therefore $4+(2/7)\times2=32/7$.

Lean verifies the required answers for every world, a finite lower-bound certificate, and a general lower-bound argument for every finite correct decision tree in the declared model. The exhibited tree attains that bound. It also proves the lower bound for every sufficient fixed selection.

Relative to the optimal fixed selection, the reduction in this model is $(6-32/7)/6=5/21\approx23.8\%$. This quantifies the value of adaptive acquisition under the declared assumptions, not a Beacon-specific saving or a measured advantage over an independent product. **Any system with the same observation options, adaptive capability and costs can attain the same optimum.** The observation problem concerns deterministic probes and one review; it does not price a complete assurance lifecycle.

See `ObservationExample.world_cost_sum_lower_bound`, `ObservationExample.optimalTree_cost` and `ObservationExample.every_sufficient_static_selection_costs_six`.

### 2.3 Why lifetime changes what is economical

In a separate model, a short certificate costs 2 and covers one review. A long certificate costs 4 and remains valid throughout the declared review period with zero reuse cost.

| Review horizon | Repeated short purchases | Long certificate | Optimal cost |
|---|---:|---:|---:|
| One review | 2 | 4 | 2 |
| Three reviews | 6 | 4 | 4 |

The short certificate wins at first; the long certificate wins over three reviews. The relative reduction over three reviews in this model is $(6-4)/6=1/3\approx33.3\%$. This quantifies the value of a longer certified lifetime under the declared prices and zero reuse cost, not a Beacon-specific saving or a product comparison. Any system with the same certificate choices, validity and costs can attain the same optimum. A separate reuse inequality includes initial construction and recurring maintenance costs, with an exact break-even threshold. These examples illustrate why instantaneous acquisition cost and lifecycle cost must not be conflated. If validity, renewal or maintenance assumptions change, the optimum may change as well.

## 3. The central mathematical contribution

It is possible to preserve today's verdict while losing the information needed for tomorrow's decision. It is also possible to preserve every specified judgment and still lose the ability to choose the cheapest lawful action later. The economics layer distinguishes these cases.

`Integration.joint_future_choices_and_cost` proves simultaneous preservation under a **single information-state projection** $\phi$. Its contracts require:

1. Current required outputs and exact updates under the declared events.
2. Preservation of every legitimate choice, not merely one common acceptable outcome.
3. The same legal action menus and immediate and terminal costs.
4. The same aggregate transition mass into each projected state.

Under these conditions, the reference and projected models give the same required output and the same legitimate choices after every finite declared event sequence. Their optimal finite-horizon costs also agree:

$$
V_H^*(s)=\bar V_H^*(\phi(s)).
$$

The value result is derived by finite-horizon induction from the action and transition contracts. It is not assumed as a premise. An optimal action in the projected model can be lifted to the original model under the corresponding cost contract.

This conditional theorem connects semantic sufficiency with economic sufficiency. It does not automatically construct a suitable projection, align arbitrary deterministic and stochastic models, or prove that the cost of constructing and maintaining the projection is lower. The concrete numerical, observation, lifetime and responsibility examples verify specified mechanisms; they are not one complete deployment-level cost theorem.

### Boundaries that matter in practice

| Tempting simplification | Why it can fail |
|---|---|
| Keep only current PASS/HOLD results. | Two evidence states can produce the same current answer and different answers after a withdrawal or new observation. |
| Keep only the minimum and maximum possible values. | The sets `{0,2}` and `{0,1,2}` share endpoints; adding the same evidence `k ≤ 1` distinguishes them for the threshold 0. |
| Remove a policy distinction because one action works for both policies. | This may discard other legitimate choices. Preserving all options requires equality of the allowed sets on the same message class. |
| Reduce both policy inputs and state information separately. | Their combination may lose a distinction that each separate reduction relied on. The joint interface needs its own proof. |
| Reuse a PASS without checking responsibility. | A recovered proof or transfer to a new holder does not terminate a pending duty. A matching authorized closure receipt is required. |

The Lean development also proves an information lower bound: an encoding that answers every permitted independent named-support query must distinguish the underlying Boolean profiles. This prevents a universal constant-size summary when the number of independently relevant distinctions grows. A bounded online representation does not imply bounded total historical storage.

### Principal formal results

All declarations below are in the `AssuranceEconomics` namespace. The complete map, hypotheses and proof boundaries are in [research_report.md](research_report.md).

| Research question | Representative checked declarations |
|---|---|
| When is a coarse observation enough? | `Numeric.trajectory_report_threshold_iff`, `Numeric.synchronized_difference_threshold_iff` |
| When does experience preserve justified decisions? | `Complexity.sound_addition_preserves_both_verdicts` |
| What can be absorbed without losing future meaning? | `Complexity.summary_preserves_all_future_outputs`, `Endpoint.group_future_equivalence_iff_same_summary`, `Complexity.finite_named_profile_embedding` |
| When can evidence terms be omitted? | `Complexity.all_context_envelopes_iff_hitting`, `Observation.sufficient_iff_hits` |
| What must still be supplied by an authorized decision maker or current context? | `Interface.selected_lawful_and_accepted_optimal`, `Interface.policy_decoder_iff`, `Interface.all_choices_iff_equal_fibres` |
| When is a lawful finite continuation possible? | `Interface.viable_iff_lawful_plan` |
| When are optimal costs preserved or equal? | `Economics.finite_horizon_value_preserved`, `Economics.same_capabilities_same_optimum` |
| What survives review and transfer? | `Responsibility.recovery_and_transfer_do_not_finalize` |
| When can one projection preserve judgments, choices and costs together? | `Integration.joint_future_choices_and_cost` |

### 3.1. Assurance asset lifecycle: construction, portability and persistence

The new `AssetLifecycle` section makes these three economic hypotheses testable under one explicit qualification contract. It distinguishes the **intrinsic proof**, its **current applicability**, and the external evidence and authority gates.

| Question | Kernel-checked conclusion |
|---|---|
| Can an existing proof support another domain? | `transport_all_candidates` proves equality of all four verdict meanings for every candidate when the declared possible-world image is exact and the corresponding predicates agree; `compose_port` composes such maps. |
| What exactly can survive a change? | `current_asset_sound` checks universal envelopes, current nonemptiness and the two HOLD witnesses; `narrowing_keeps_old_asset_meaning` reuses the same intrinsic proof under a checked narrowing guard. Losing a witness, widening the worlds or changing the goal does not automatically preserve the verdict. |
| Does reuse deliver the same assurance? | `correct_verdict_has_asset` proves semantic existence, not efficient discovery. `stage_agrees_with_qualified_direct` proves equality to any independently qualified direct verdict. `stage_eligibility_exact` keeps current evidence and authority separate. |
| Can reuse erase responsibility? | `trace_preserves_duty_anchor_origin`, `new_duty_survives_suffix` and `trace_pending_blocks_finalization` preserve source-indexed duties and anchors in any finite review/transfer trace without a certified closure. |
| When is reuse cheaper? | `trace_strict_savings_with_both_setups` charges checking, repair and verification even on failed or unverified attempts followed by full rebuilding. |

The cost identity sums the charged work of certified direct, reused and fallback plans over the actual stage list. If `S_D,S_C` are assigned fixed costs, `B` is the sum of baseline direct costs avoided by successful reuse, and `E` is all added check, repair and verification work (including failed attempts), then the reused plan is strictly cheaper **iff**

$$
S_D+E<S_C+B.
$$

`qualified_lifecycle` connects the current per-stage proof, exact world correspondence, equality with any qualified direct verdict, external permission gates, no-closure duty trace and this charged-cost boundary. These are conditional theorems for declared tasks; the plan constructors do not prove that a tagged reused asset was historically available or actually invoked. Such provenance, failed and incomplete tasks, actual effort and prices require separate observation. No general real-world economic or product advantage follows.

### 3.2. From formal assurance to independently checkable assets

**Assurance should be independently checkable, maintainable and conditionally reusable.** This matters to audit firms, internal audit teams and other assurance providers: a proof produced by one party must be evaluated against the verifier's own current evidence, declared requirements and authority.

The [executable lifecycle companion](examples/asset-lifecycle/AssetLifecycleVerifier.lean) connects the public `AssetLifecycle` and `Responsibility` semantics to the Lean functions that actually perform the review. Python generates the synthetic fixtures and checks replay outputs; it is not a second judgment engine.

| Capability | What is checked in the declared finite model |
|---|---|
| Independent verification | Provider and verifier are distinct modeled roles. Exact asset-content binding, verifier-side authorization, current possible worlds and the transport condition for the full declared candidate menu are checked separately from the intrinsic proof. A qualified reuse agrees with qualified direct judgment. |
| Evidence and asset lifecycle | Expiry or withdrawal can expand the possible worlds and invalidate a former PASS. A HOLD whose witness is lost cannot be reused simply because a new direct verdict is also HOLD. |
| Responsibility continuity | A new PASS or a change of holder does not close an outstanding duty. A closure requires its own matching authorized receipt and removes only that source. |
| Finalization | For any finite trace from the initialized state, successful finalization entails accepted execution and effect-confirmation events in that order within the final review epoch, with no pending duty. |

The significance is the ability to **check the conditions of reuse and responsibility continuity through an executable verifier**, rather than rely on a proof label, a provider's assertion or a matching verdict alone. This is a concrete research foundation for verifier-side assurance infrastructure.

**Reproducible evidence (Lean 4.19.0, synthetic data only)**

- 95 explicit theorem declarations in the companion: 35 bridge lemmas and 60 new named lifecycle-runtime theorems, all kernel-checked. The named 60-theorem dependency audit permits only the standard axioms used by the core proof package.
- 9 scenarios, 60 actions and 488 regression assertions, including lost evidence and HOLD witnesses, invalid transport, unauthorized reviews, wrong-owner and stale receipts, duplicate closure and post-finalization expiry.
- 30,000 evaluated requests (3 workloads × 5 methods × 5 repeats × 400 requests); complete verdict sequences agree across the five methods for each workload. In each 400-request asset-cache run, intrinsic asset certification calls fell from 400 to 1. Current applicability and authorization were still checked per request; fallback reconstruction was performed and included in elapsed time when reuse failed.

| Median elapsed ms per 400 synthetic requests | PASS | FAIL | Mixed |
|---|---:|---:|---:|
| Direct judgment | 46.321 | 1,450.101 | 46.780 |
| Direct judgment with context memoization | 43.304 | 1,447.187 | 43.609 |
| Direct finite-asset construction | 46.479 | 1,587.247 | 44.793 |
| Asset reuse with repeated intrinsic check | 92.331 | 3,104.230 | 93.267 |
| Asset reuse with certified intrinsic cache | 61.053 | 2,855.954 | 70.634 |

These are recorded Lean-runtime measurements, not human work estimates. The direct and direct-memoized alternatives were faster on all three workloads. Reuse qualification, construction/checking work avoided, and economic advantage are distinct questions. The evidence does not establish a total-cost or product advantage.

**Research boundary.** Actor identity, evidence authenticity, the clock, authorization and real execution/effect are trusted external inputs in this synthetic model. The program is not a production authentication or persistent ledger system; it is not third-party certification, proof of institutional independence or audit-standard compliance. It is intended only for synthetic input: the trace records the read asset content. Commercial deployment and actual audit outcomes require independent validation.

[Browse the Lean verifier and proofs](examples/asset-lifecycle/AssetLifecycleVerifier.lean) · [Reproduction script](examples/asset-lifecycle/reproduce.py) · [Recorded evidence (ZIP)](examples/asset-lifecycle/observed_results.zip)

### 3.3. Exact revalidation and assurance asset performance

**The objective is not just a reusable proof. It is reusable assurance whose continued validity can be checked with less work.** The 18 December executable study reduced intrinsic certification calls from 400 to 1, but its asset path was slower than direct judgment on all three measured workloads. The [19 December performance study](examples/asset-lifecycle/performance/) addresses that result directly: which computations can be eliminated without weakening the original verifier?

- **61 new kernel-checked named theorems** establish exact applicability, evidence-key equality, prepared indices, uniform fast paths, incremental count laws, cost boundaries and equality of the indexed/prepared-policy lifecycle transitions to the original.
- **Nine original scenarios, 60 actions:** original, indexed and prepared-policy traces are byte-identical to the published archive. Each passes the original 488 regression assertions. The original core and lifecycle verifier are unchanged.
- **170,000 evaluated Lean requests** in two fixed-policy comparison suites; **108,000 additional Python event requests** in a separate synthetic delta study. Complete verdict sequences, and asset reuse eligibility where applicable, agree with the respective reference computations. The direct comparators receive the same available indexing, memoization, uniform-decision and delta techniques.

The mathematical gain is conditional elimination of redundant work: for example, if a current PASS asset is applicable, a narrowing of its possible worlds preserves envelope applicability provided it remains nonempty; if worlds are added, only the newly added worlds need the envelope check. A lost HOLD witness, failed transport, revoked authority or empty world set is still handled exactly as required. A shared verdict alone is not permission to reuse.

For the recorded FAIL workload, the asset path fell from 6,401.058 to 38.241 ms per 400 requests (about 167×, **within the same new synthetic measurement suite**, comparing list checks against prepared indices plus exact context memoization). The equivalently indexed and memoized direct path was 30.755 ms. This is an improvement over the unoptimized asset implementation, not a claim of superiority to the direct path.

The stronger uniform comparison gives the following separately measured medians (ms per 400 requests; both methods use memoization):

| Workload | Optimized direct | Optimized asset |
|---|---:|---:|
| PASS | 10.671 | 11.091 |
| FAIL | 39.147 | 34.940 |
| Mixed | 18.940 | 22.467 |
| Distinct evidence contexts | 638.843 | 624.431 |
| Transport / authorization | 24.024 | 22.475 |

The observed ranges overlap for several modes; the fastest method depends on the workload. This is not evidence for a universal or proprietary runtime advantage. The benchmarks measure fixed-policy, fixed-asset mathematical requests (including preparation and current qualification, not complete ledger I/O, asset issuance or human work). The Python delta implementation is independently checked by explicit set recomputation; its mutable implementation is not an end-to-end Lean theorem. The uniform fast paths have local equivalence proofs, separate from the complete trace adapters.

The economic significance is that **the production of independently checkable, conditionally reusable assurance assets and the runtime cost of verifying them can be studied together**, with exact safety conditions and strong comparison methods. Institutional independence, real evidence authenticity, actual total costs and commercial deployment performance remain separate validation questions.

[Detailed performance study and proof map](examples/asset-lifecycle/performance/) · [Lean proof modules](examples/asset-lifecycle/performance/proofs/) · [Reproduction](examples/asset-lifecycle/performance/reproduce.py) · [Recorded evidence (ZIP)](examples/asset-lifecycle/performance/observed_results.zip)

## 4. Relationship to established research and engineering practice

The economic problem is not unique to Beacon × finite closure. Established research demonstrates the value of goal-level specification, state abstraction, adaptive evidence acquisition, change-aware assurance and compositional verification. The relevant question is how those capabilities relate to an assurance framework that also preserves future judgments, legitimate options and scoped responsibilities.

The following five studies are selected for their relevance to **assurance economics**, not as a ranking of research quality or an exhaustive novelty review.

| Research and primary source | Established result or case study | Connection to this research |
|---|---|---|
| **Propane** — Beckett et al., [*Don't Mind the Gap: Bridging Network-wide Objectives and Device-level Configurations*](https://doi.org/10.1145/2934872.2934909), ACM SIGCOMM 2016 ([Best Paper Award](https://conferences.sigcomm.org/sigcomm/2016/awards.php)) | Compiles high-level routing objectives into router-level BGP settings with formal policy guarantees; evaluated on data-center and backbone network configurations at the scale of hundreds or thousands of routers. | Goal-derived configuration is an established and consequential engineering direction. Here the question is which assurance-specific observation and setting decisions can be derived while preserving legitimate choices, evidence validity and responsibility. |
| **MDP model minimization** — Givan, Dean and Greig, [*Equivalence notions and model minimization in Markov decision processes*](https://doi.org/10.1016/S0004-3702(02)00376-4), *Artificial Intelligence* 147 (2003), 163–223 | Stochastic bisimulation provides a basis for reducing MDPs while retaining optimal policies. | This is a mathematical precedent for the cost-preserving quotient. The present work imposes additional assurance-output, event-update and legitimate-choice contracts on the same projection. It does not claim a new general MDP minimization theory. |
| **Cost-sensitive active learning** — Golovin, Krause and Ray, [*Near-Optimal Bayesian Active Learning with Noisy Observations*](https://papers.nips.cc/paper_files/paper/2010/hash/1e6e0a04d20f50967c64dac2d639a577-Abstract.html), NeurIPS 2010 | Develops adaptive test selection with performance guarantees, including unequal test costs and correlated noise. | Adaptive information acquisition is not a Beacon-specific capability. The present numerical and decision-tree examples show how a declared assurance question defines required distinctions and how observation cost can then be optimized. They do not compete with the paper's general approximation guarantees. |
| **ACCESS** — Wei et al., [*Assurance Case Centric Engineering of Safety-critical Systems*](https://doi.org/10.1016/j.jss.2024.112034), *Journal of Systems and Software* 213 (2024), 112034 | Automates evaluation and change-impact analysis of model-based assurance cases and integrates formal evidence; includes an autonomous underwater vehicle case study. | Assurance evolution and the reduction of repeated work are established engineering concerns. The present framework specifies information-preservation, cost and pending-duty conditions for economic reuse; it is not a replacement for ACCESS or a larger engineering-tool comparison. |
| **ScenicProver** — Vin et al., [*A Framework for Compositional Probabilistic Verification of Learning-Enabled Systems*](https://arxiv.org/abs/2511.02164), preprint first posted 2025, [2026 revision record](https://people.eecs.berkeley.edu/~sseshia/pubs/b2hd-vin-arxiv25.html) | Combines contracts, testing, Lean proofs and assumptions. The authors report stronger probabilistic guarantees than monolithic testing at the same computational budget in their case studies. | This supports the research importance of making evidence and verification budgets work together. The present work examines exact finite observation, future-choice and cost preservation, together with separate responsibility invariants. It does not establish superiority over ScenicProver's probabilistic or compositional verification. |

These published works provide meaningful precedents and serious alternatives, not evidence of the performance of this repository. Their case-study results cannot be combined with this repository's synthetic percentages to form a comparative ranking. This is a targeted comparison of research aims and stated results based on primary publication and author records, not a proof-by-proof reduction or independent replication.

For a broader comparison of the underlying numerical and semantic construction, including contract-based design, runtime verification and evidence maintenance, see the related [foundations review](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations/tree/53bb250c5906fdca613ffbdbb512673273d299c7#8-relationship-to-existing-mathematical-theories-and-potential-framework-level-novelty).

## 5. What is established — and what remains to be tested

**Established:** a set of machine-checked conditions, exact finite examples and counterexamples that explain when assurance information can be reduced, technical settings derived, evidence reused, legitimate options preserved and costs optimized. The contribution is the specific connection of these mechanisms to numerical assurance and responsibility, using established mathematical ingredients.

**Comparison discipline:** `Economics.same_capabilities_same_optimum` proves equality of finite optima when each nonempty candidate family can simulate the other's candidates without increasing the declared cost. This prevents an advantage from being attributed to the framework merely because a comparator was denied a useful method.

An independent comparative evaluation should fix the guarantee requirements, admissible worlds, information availability, legitimate choices, permitted changes, responsibility obligations and accounting rules in advance. Independent existing approaches may use their own strongest algorithms, optimizations and combinations, but must not import Beacon-specific proof constructions, implementation or derived answers as their supposedly independent baseline. A separate equal-capability calculation may legitimately demonstrate mathematical equivalence. Null results and unfavorable cost cases are valid outcomes.

**Not established by this release:**

- Universal economic superiority, world-first status, patent novelty or irreducibility to established mathematics.
- General savings in monetary cost, latency, CPU, human effort or cognitive load. The information and interface results explain when inputs can be derived or omitted, not how easily humans will operate a particular interface.
- Unconditional evidence reuse, a universal six-state assurance model, or constant-size archives under arbitrary new queries and withdrawals.
- Global optimality over unknown configurations; the configuration theorem selects an optimum within candidates accepted by a sound checker, which need not be complete.
- An end-to-end operational proof or industrial benchmark of all three assurance domains. Real-world model validity, evidence authenticity, authority, execution and effect still require independent justification.

Cost assessment in deployment must account for acquisition, proof construction, verification, maintenance, invalidation, revalidation, human decisions, exceptions, handoff and final responsibility processing. A smaller representation, a fixed judgment origin or a stronger bound alone does not guarantee lower total cost.

The larger research experiments and operational benchmarking are separate from the Lean proof package; see the companion evidence in §5.2. No unverified numerical result from those experiments is presented here as a Lean theorem. The release is an inspectable research contribution, not independent peer review or certification.

### 5.1. CoffeeBench: empirical conditions for economic advantage

The formal results above identify conditions under which assurance-preserving reuse and abstraction can reduce work without weakening the declared requirements. The separate [CoffeeBench Assurance study](https://github.com/GhostDriftTheory/coffeebench-assurance/blob/0e9a4d605bfb3ceaff31fabb581c8ad34a305c5a/REPORT.md) provides observed resource use under a shared task and grading contract. This supplementary analysis connects these two levels to a third: **the conditions under which enterprise adoption can have a lower total cost**. It is a conditional cost calculation, not an additional experiment or Lean theorem.

A complementary application of this research is [Gray-Zone Assurance](https://github.com/GhostDriftTheory/beacon-gray-zone-assurance/tree/77ce61a1fcc5d2a0c2aa7b50f197af46a7c4dcce), which formally derives the evidence precision needed for a declared quantitative audit judgment, the forecast-error tolerance and viable order menus for a declared logistics model, and evidence-retention conditions under specified future changes. These results address **which work may be unnecessary without sacrificing the required guarantee or justified choices**. The CoffeeBench observations below examine related assurance mechanisms in a scripted business environment; the later Gray-Zone theorems were not part of those experiments. Actual acquisition, verification, maintenance and responsibility costs still determine whether the identified opportunities translate into lower total cost.

#### Observed comparison

The amended timed implementation study, finalized on 8 December 2026, compares C (neutral specification; conventional techniques permitted) with D (additionally given five frozen asset exports and source materials). Both passed all six stages per condition under the specified grading contract (12/12 stages and 372 independently replayed actual executions in total). This establishes matching pass outcomes on the tested requirements, not equivalence for every possible deployment.

| Resource, summed over the two paired histories | C | D | D − C |
|---|---:|---:|---:|
| Noncached input tokens | 221,141 | 250,165 | +29,024 |
| Cached input tokens | 8,518,272 | 7,526,016 | −992,256 |
| Output tokens | 92,906 | 88,356 | −4,550 |
| Total tokens | 8,832,319 | 7,864,537 | −967,782 |

D used **10.957280% fewer total tokens** and **3.786758% less aggregate observed AI implementation time** (2,428.813433 s versus 2,336.840140 s). D was 10.011390% slower in history A and 14.824322% faster in history B. These are descriptive observations from two paired histories and one seed, not human labor measurements or independent economic observations for each of the 372 executions.

#### API usage cost: exact break-even condition

Let $p_u,p_c,p_o$ be common nonnegative linear prices per million noncached input, cached input and output tokens, respectively. Cached tokens are already included in total input; reasoning output is already included in total output. Neither is counted twice. Assuming these recorded categories are billed once at the stated rates, the C-minus-D usage cost for the observed aggregate is

$
s=\frac{992256p_c+4550p_o-29024p_u}{10^6}.
$

Thus D has strictly lower usage cost if and only if $992256p_c+4550p_o>29024p_u$; equality is break-even. For $p_u>0$, let $r=p_c/p_u$ and $q=p_o/p_u$. The equivalent condition is

$
r>\frac{29024-4550q}{992256}.
$

| Output/input price ratio $q$ | Cached/input ratio $r$ required for strictly lower D cost |
|---:|---:|
| 1 | > 2.4665% (approximately) |
| 2 | > 2.0079% |
| 4 | > 1.0908% |
| 5 | > 0.6323% |
| 6 | > 0.1737% |
| 8 | Any nonnegative ratio, including zero |

For example, a hypothetical $r=0.10$, $q=4$ gives a **6.1195% reduction in usage cost**, whereas $r=0.01$, $q=4$ gives a **0.1330% increase**. Equal prices for all tokens give the observed 10.957280% reduction. These are recalculations of the recorded usage, not provider quotes or actual invoices. Flat-rate contracts, minimum commitments, tiered pricing, cache writes, and separately billed tools may require a different billing model.

#### Enterprise adoption: total cost and sensitivity

For a prospective decision at the same required assurance quality, define the incremental quantities relative to C:

- $F$: additional one-time adoption cost of D, including preparation, integration and training as applicable;
- $M$: additional annual fixed maintenance/support/licensing cost; $T$: evaluation horizon in years;
- $n$: positive number of comparable aggregate work units (one unit is the combined scale of the two observed histories, not one transaction, inference or test case);
- $s$: usage saving per unit under the assumed billing and workload model;
- $h$: net human hours saved per unit (negative if D requires more); $w>0$: fully loaded hourly labor cost;
- $k$: other net incremental variable cost per unit, including any extra computing, evidence storage, revalidation or variable licensing cost not already counted.

With constant unit economics and undiscounted costs, the total C-minus-D saving is

$
\Delta=n(s+wh-k)-F-TM.
$

The exact break-even condition is $\Delta=0$; D is strictly preferable on cost alone if and only if $\Delta>0$. Equivalently,

$
h>\frac{(F+TM)/n+k-s}{w}.
$

When $F+TM\ge0$ and $s+wh-k>0$, the smallest positive integer volume for strictly lower D cost is $\lfloor(F+TM)/(s+wh-k)\rfloor+1$. If the unit saving is nonpositive, a nonnegative fixed increment cannot be recovered by increasing volume alone. The model can be extended to different unit workloads, discounting or changing costs; repeated use of the observed aggregate here is a sensitivity assumption, not a measured scaling law.

For illustration only, set $p_u=300$ JPY per million tokens, $r=0.10$, $q=4$, $w=5,000$ JPY/hour, $T=1$ and $k=0$. The observed aggregate would cost 433.37766 JPY for C and 406.85718 JPY for D, giving $s=26.52048$ JPY.

| Assumed comparable units $n$ | Break-even human minutes saved per unit: $F=30,000$, $M=20,000$ JPY/year | $F=100,000$, $M=100,000$ JPY/year |
|---:|---:|---:|
| 10 | 59.68 | 239.68 |
| 100 | 5.68 | 23.68 |
| 1,000 | 0.28 | 2.08 |

D must save more than the unrounded threshold. In the same scenario with 50,000 JPY additional fixed cost, the minimum volumes are 1,886 units with no human time saving, 456 with one minute saved per unit, and 113 with five minutes saved per unit. These assumed values illustrate why even small human-work differences may matter more than token savings; they do not establish that such savings occur. Include all relevant incremental costs within the chosen decision boundary without double counting. Historical sunk costs may be excluded from a prospective adoption decision, but not silently omitted from a retrospective research-cost comparison.

#### Evidence boundaries and reproducibility

- **Observed:** matching test pass outcomes and the resource differences above. Only fragments of the frozen assets were observed in direct execution; unchanged Goal or full assurance-kernel reuse and causal attribution were not established.
- **Derived:** the usage-price boundary and total-cost inequalities, under their stated assumptions. The integer token counts and formulae permit independent arithmetic reproduction.
- **Unmeasured:** actual monetary cost, human effort, common preparation/support, licensing and long-term maintenance, and population-level or framework-specific causal superiority. Supplementary reuse tests gave the strong conventional comparator the same recomputation counts as D; some D CPU and evidence-storage observations were worse. These costs must not be excluded from deployment accounting. The earlier invalid-specification trial is not included in this valid paired comparison; its incurred effort remains preserved in the source archive.

The formal results, empirical comparison and conditional economic analysis are complementary, not interchangeable. The primary study's conclusion, **TOTAL_MONETARY_COST_UNDETERMINED**, is unchanged. No new model runs, formal proofs, or changes to the original evidence were made for this supplementary calculation.

Sources (fixed public revision, 8 December finalized record): [RESULT.json](https://github.com/GhostDriftTheory/coffeebench-assurance/blob/0e9a4d605bfb3ceaff31fabb581c8ad34a305c5a/RESULT.json) (study.resource_totals and paired_observations) · [REPORT.md](https://github.com/GhostDriftTheory/coffeebench-assurance/blob/0e9a4d605bfb3ceaff31fabb581c8ad34a305c5a/REPORT.md) (Timed implementation study; Supplementary executable evidence).

### 5.2. Companion Gray-Zone lifecycle comparison (separate executable evidence)

The December 17 synthetic studies compare exact mathematical outputs against strong general LP, cached proof, basis-repair and same-formula controls, not a weakened rules-only baseline. The companion research archive is **`Assurance_Asset_Lifecycle_Evidence_20261217.zip`**, for release tag **`assurance-asset-lifecycle-2026-12-17`** (see [Releases](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/releases)). Its Python dependencies are optional and are not needed for the Lean build.

- 4,104 support-boundary requests on nine declared histories: 10,260 threshold decisions and 28,809 direct queries to an independent SMT checker, with no mismatches.
- Original run, median seconds: cached LP 5.380, LP with basis repair 5.998, specialized formula plus LP/repair 2.602, same-formula control 2.589. An independent rerun gave 6.408, 6.198, 2.930, 2.908 respectively. Repair can reduce search count yet raise elapsed time; that observed slowdown reversed in the rerun. Equal mathematical capabilities removed any observed specialized-method advantage in this comparison.
- 800 source-specification audit/logistics checks and 360 inverse-budget cases agreed with exact independent SMT predicates. A separate 540-case logistics test (including 90 no-ops) reduced predecessor computations from 75,600 to 9,758 without changing modeled outputs; change detection still inspected 75,600 period inputs. For the 450 actual changes alone, the corresponding counts are 63,000 to 9,758, with 63,000 input comparisons.
- A connected modeled lifecycle regression performed 528 state checks and 1,584 direct target-coordinate SAT queries with no mismatches; it included 144 review-preserving recovery paths, 96 invalid receipts and 12 simultaneous-review isolation checks.

These are synthetic implementation and numerical regression results, not human work measurements, not independent AWS product execution and not proof that one framework has exclusive mathematical capabilities. The prior CoffeeBench evidence is preserved unchanged. Reproduction, dependency versions, raw observations, adverse cases and the proposed independent work-study protocol are in the companion archive. All research numbers are separate from the Lean theorem audit.

## 6. Verification and reproduction

Install Lean through [elan](https://github.com/leanprover/elan), then run from the repository root:

```sh
lake --wfail build
lake env lean -DwarningAsError=true AssuranceEconomics.lean
```

The pinned toolchain is **Lean 4.19.0**. The core theory imports `Std` and `Lean`, both supplied with the toolchain; it has no external Lake packages or Python dependency. The separate executable companion uses Python 3 (standard library only) to generate synthetic fixtures and orchestrate reproducible Lean execution.

The delivered Lean source contains **208 explicit theorem declarations**. Its automatic dependency audit also covers generated declarations. The recorded local run reports:

```text
AXIOM AUDIT PASSED: 445 theorems; 797 safe project declarations.
```

The audit covers every theorem and safe definition in the `AssuranceEconomics` namespace, rejecting project logical axiom declarations and transitive dependencies outside `propext`, `Quot.sound` and `Classical.choice`. Finite certificates use ordinary kernel-checked proof terms, not native-evaluation proof shortcuts. The declaration counts are verification metadata, not a metric of novelty or economic impact.

Both commands passed for the delivered core source before publication. The CI workflow repeats them with warnings treated as errors on pushes and pull requests, and also builds, audits and replays the executable asset and performance companions. It can be dispatched manually. The badge reports the repository's actual CI status; it does not imply that the timed benchmarks are rerun on every commit.

The optional companion can also be reproduced from the repository root:

```sh
lake env python3 examples/asset-lifecycle/reproduce.py
# Optional: rerun the recorded benchmark workload (timings will vary).
lake env python3 examples/asset-lifecycle/reproduce.py --benchmark
```

The replay verifies the nine recorded deterministic traces and checks the archived pointwise benchmark results; wall-clock timings are rerun only with `--benchmark`.

The performance extension uses the same pinned toolchain and original source, not a duplicate of the earlier study:

```sh
lake env python3 examples/asset-lifecycle/performance/reproduce.py
# Optional: rerun the timed performance comparison; use a new output directory.
lake env python3 examples/asset-lifecycle/performance/reproduce.py --benchmark --output /tmp/assurance-performance-run
```

The default performance replay checks the archived primary measurement records, the 61 named theorem dependencies and the three byte-identical trace implementations. It does not rerun wall-clock benchmarks. Timing is optional and machine-dependent.

### Eight core files and isolated executable companions

| File | Purpose |
|---|---|
| [README.md](README.md) | Economic significance, proof results, related research and verification |
| [research_report.md](research_report.md) | Mathematical specification and proof map (Japanese) |
| [index.html](index.html) | Reader-facing mathematical overview (Japanese) |
| [AssuranceEconomics.lean](AssuranceEconomics.lean) | All definitions, proofs, finite certificates and axiom audit |
| [lean-toolchain](lean-toolchain) | Pinned Lean version |
| [lakefile.toml](lakefile.toml) | Build configuration |
| [lake-manifest.json](lake-manifest.json) | Empty external dependency lock |
| [.github/workflows/verify.yml](.github/workflows/verify.yml) | CI build and audit |

The eight core files and the three original [lifecycle companion files](examples/asset-lifecycle/) remain in place. The [performance extension](examples/asset-lifecycle/performance/) is isolated inside that companion: seven Lean proof modules, a separate benchmark directory, one study guide, one reproducer and one compressed synthetic evidence record. It imports the unchanged core and lifecycle verifier, not the other way around. It deliberately does not duplicate upstream sources or publish development logs and preliminary measurement variants. Earlier companion studies remain distributed separately as release evidence. Private implementations and commercial technologies remain outside this distribution. The core mathematical examples remain reproducible using the core Lean source alone.

### Relationship to the two foundations repositories

| Public source (fixed revision) | Research role |
|---|---|
| [Beacon × Finite Closure — Mathematical Foundations](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations/tree/53bb250c5906fdca613ffbdbb512673273d299c7) | Finite numerical assurance, evidence semantics and realization |
| [Responsibility OS — Mathematical Foundations](https://github.com/GhostDriftTheory/responsibility-os-foundations/tree/7c3f08d5abd07ee00b5f48ae2601386923302387) | Judgment, evidence evolution and responsibility continuity |
| **This repository** | Observation and configuration economics, complexity absorption, choice-preserving and cost-preserving abstraction |

These are the public sources consulted, not imported package dependencies. The two normalized matrices are traced to `ResponsibilityOS.AssuranceEvolution.BeaconCase.operator_representation` in the second source. This release proves its declared models independently; it does not assert a joint build of the two upstream repository versions.

## 7. 日本語での要点

**保証対象が複雑化し、環境が変化し、経験が蓄積しても、保証品質・正当な選択の自由・責任を損なうことなく、保証管理に必要な負担を抑制できる条件を明らかにする。** これが本研究の目的です。

Beacon×有限閉包の基礎数理と責任OSの研究を踏まえ、判断原点の維持、経験による判断能力の蓄積、複雑性吸収、直観親和性、AI・システム・サイバーの三位一体の保証を、経済性の視点から整理しています。特に、将来の判断に必要な区別だけを保持することと、人間が決めるべき目的・価値・選択を残しながら技術的な設定を数学から導出することを重視します。未知を自動承認したり、保証が回復しただけで旧義務を消したりすることはありません。

今回のLeanは、限定した有理力学モデルで誤差1/3でも必要な入力識別ができること、指定した更新・照会条件で6端点状態へ縮約できること、将来の判断・全正当選択肢・有限期間の最適費用を同じ射影で保存する条件を証明しています。さらに、7世界・5観測の宣言モデルで、固定取得の最小費用6に対し適応取得の最小期待費用32/7（23.8%減）を厳密に証明しています。証拠寿命の別モデルでは、三回の審査費用が6から4になります。

Propane、MDP最小化、費用付き能動学習、ACCESS、ScenicProverは、それぞれ目的からの設定導出、縮約、観測最適化、変化への対応、異種証拠の活用に関する重要な先行研究です。本研究は個々の原理を独占的に発見したという主張ではなく、具体的な保証・選択・責任の意味を保持する経済性の条件へ接続する数理構成を提示します。

**「必ず安くなる」ことではなく、どの条件で省けるか、どの区別は省けないか、いつ同じ費用になるかを明示すること**が本研究の価値です。Leanの費用数値は仮想価格による限定モデルのもので、実測値ではありません。同じ適応手段を持つ既存方式は同じ最適値を達成でき、独立した強い既存方式に対する総費用優位や人的負担の削減は未立証です。詳細は[研究報告書](research_report.md)と[Lean本体](AssuranceEconomics.lean)を参照してください。

さらに、[CoffeeBenchの補足分析（第5.1節）](#51-coffeebench-empirical-conditions-for-economic-advantage)では、双方が所定の品質基準を満たした比較実験でDの総トークン数が10.957%少なかった実測値を起点に、API料金・導入費・保守費・人的工数を含む経済的優位の成立条件を導出しています。例えば、出力単価が通常入力単価の4倍なら、キャッシュ入力単価が通常入力単価の約1.091%を超える料金体系では、観測された利用量に対するDのAPI費用が低くなります。実際の総費用や人的負荷の削減は未測定であり、Beacon×有限閉包固有の優位を示すものではありません。数理的根拠、比較実験、企業採用の損益分岐条件を接続する補足分析です。

**独立検証可能な保証資産への発展（第3.2節）**：今回の追加成果は、保証提供者から証明を受領した検証者が、自らの宣言条件、現時点の証拠・権限のもとで、保証資産の適用可否を検査する合成モデルです。形式証明したLean検査関数をそのまま実行し、証拠失効後の旧資産の適用不能、新しいPASSの取得と旧責任の個別解消の分離、同じ審査世代における実行・効果確認・最終確定を接続しました。監査法人や内部監査部門が使用する独立検証基盤への研究上の足掛かりです。既存の橋渡し35定理に加え、新規60定理と合成シナリオの488件の検査が成功しました。比較実験で資産の内在的証明確認回数は400回から1回に減りましたが、直接判定方式より速くなることは確認できませんでした。実世界の第三者認証、制度上の独立性、監査基準への適合や費用削減率を証明するものではありません。[実行コードと再現資料](examples/asset-lifecycle/)を公開しています。

**保証資産の実行性能への発展（第3.3節）**：12月18日に残った「認定回数は減るが直接判定より遅い」という課題に対し、追加61定理によって、索引・差分条件・一様判定・証拠キーの同値性と、元のライフサイクル遷移を変えない条件を形式化しました。公開済みの9シナリオ・60操作の結果は三つの実装でバイト単位に一致。Leanの延べ17万要求と別のPython差分実験の延べ10万8,000要求で、判定・旧資産の再利用適格性を照合しました。特定のFAIL負荷では資産方式の中央値を約167分の1に削減していますが、同等の最適化を認めた直接判定との優劣は負荷によります。**独立保証の意味を維持しながら、どの計算が省けるかを証明すること**が本成果の意義です。実世界の監査費用、商用性能、固有の速度優位を立証するものではありません。[詳細・再現コード・証拠](examples/asset-lifecycle/performance/)。

## How to cite

AI Assurance, Inc. (2026). *Beacon × Finite Closure — Mathematical Foundations of Assurance Economics*. GitHub repository. https://github.com/GhostDriftTheory/beacon-finite-closure-economics

---

Copyright © 2026 AI Assurance, Inc. All rights reserved.

No patent license is granted by this publication. No copyright license is granted beyond rights required by applicable law or GitHub's Terms of Service.
