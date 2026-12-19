# Assurance Asset Performance — Exact Revalidation and Economic Boundaries

**AI Assurance, Inc. / 株式会社AIアシュアランス** · 2026-12-19

**An independently certified assurance asset should remain useful when evidence changes — without relaxing applicability, authority, or responsibility continuity.** This companion connects the existing lifecycle verifier to exact indexing, context reuse, incremental validation and a conditional cost boundary. It preserves the previously published core and executable verifier, rather than replacing them.

- **61 additional kernel-checked named theorems** across seven proof modules. The indexed and prepared-policy trace adapters preserve the entire original transition result for every modeled action and final state for any finite action list. Uniform fast paths and incremental count laws have separate local proofs.
- **Nine original scenarios / 60 actions:** the original, indexed and prepared-policy traces are byte-identical to the 18 December archive; each passes the original 488 regression checks.
- **170,000 evaluated Lean requests** (five synthetic workloads, 9 + 8 methods, five repetitions of 400) and **108,000 Python event requests** (three workloads, six methods, five repetitions of 1,200), checked pointwise against the reference verdicts and, for asset methods, current reuse eligibility.
- The optimized direct alternatives receive equivalent indexing, memoization and applicable uniform/delta shortcuts. The observed timing ranges overlap in several conditions; no universal or exclusive speed advantage is claimed. The performance measurements are fixed-policy, fixed-asset requests, not complete ledger execution or measured human work.

### Reproduce

From the repository root, using the pinned Lean 4.19.0 toolchain and Python 3 (standard library only; recorded Python experiment used 3.12.16):

```sh
lake env python3 examples/asset-lifecycle/performance/reproduce.py
# Optional: independently rerun all timed synthetic workloads, five repetitions
lake env python3 examples/asset-lifecycle/performance/reproduce.py --benchmark --output /tmp/assurance-performance-run
```

The first command builds the pinned core and companion, audits the 61 named theorem dependencies, replays all three implementations and checks the archived primary benchmark records and counts. It does **not** rerun the timed measurements. The second command reruns them; wall-clock results vary. Outputs default to a temporary directory; explicitly supplied output directories must not already exist. No external Lake packages or Python packages are required.

[Proof modules](proofs/) · [Benchmark sources](benchmarks/) · [Reproduction script](reproduce.py) · [Recorded evidence](observed_results.zip) · [Original lifecycle verifier](../AssetLifecycleVerifier.lean) · [Core research](../../../README.md)

---

## 詳細研究報告 — 独立保証の意味を変えず、計算を減らす条件

### 1. 結論

保証資産そのものが常に直接判定より速いという仮説は成立しない。一方、同じ判定・再利用適格性・ライフサイクル結果を維持する高速化を、実際のLean検証器から構成できることを確認した。

成果は、(1) 指定コミットのコードに接続する61個の新規定理、(2) 全8種類のライフサイクル遷移についてResult全体（状態も含む）の等式、(3) 原公開の9トレース・60操作と元実装・2種類の高速実装のバイト単位での一致、(4) 直接側にも索引、メモ化、一様判定、差分カウンタ等を認める測定である。

核心は**認定・適用判定・意味輸送・直接判定を分離し、どの計算をいつ省略できるかを形式化したこと**にある。これは認定回数の経済性をCPU性能の経済性につなぐ一歩だが、他方式が使えない独占的な高速化や商用ROIを立証したものではない。

### 2. 基準資料と監査

比較起点は [指定コミット eab66f51fe462a479aa015c8456c74b158e98d3b](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/commit/eab66f51fe462a479aa015c8456c74b158e98d3b)。元の4ファイルは既存のリポジトリ内の場所から直接読み、そのSHA-256が指定コミットと一致することを再現スクリプトで確認する（複製ファイルは置かない）。Lean 4.19.0で元のAssuranceEconomics.leanの監査を実行し445定理・797安全宣言の監査成功、元Verifierの60定理公理監査と9トレース結果を公開アーカイブと比較、一致を確認した。元公開の検証項目488件は元のトレースと保存物に対する確認であり、今回の新規定理数とは別。今回の3実装それぞれに対して元のcheck_resultsを適用した結果も保存した。

元公開の400要求・5反復の中央値（ms）：
| 負荷 | 直接 | 直接メモ | 直接構築 | 毎回資産認定 | 資産認定キャッシュ |
|---|---:|---:|---:|---:|---:|
| PASS | 46.321 | 43.304 | 46.479 | 92.331 | 61.053 |
| FAIL | 1450.101 | 1447.187 | 1587.247 | 3104.230 | 2855.954 |
| MIXED | 46.780 | 43.609 | 44.793 | 93.267 | 70.634 |

認定400回→1回と、全3条件で直接判定より遅かったことは両立する。これらは2026-12-18公開値で、今回の再測定の絶対時間と混用しない。今回の測定コードは固定Policy・固定資産のスナップショットを比較し、完全な台帳出力・JSON出力を毎要求タイマー内に含むものではない。

### 3. 保証同値性の必要十分条件

元のreusableは role ∧ grant ∧ applicableCheck ∧ menuOK。公理として「同じ結論なら使える」を置かない。現在の候補世界をX、資産に登録された包絡をE、HOLD証人をa,b、固定基底をBとする。

- PASS/FAIL：X≠∅ かつ X⊆E（必要十分）。認定済み資産の固有性が前提。
- HOLD：a∈X かつ b∈X（必要十分）。同じ賛否の別証人があっても旧資産に適用できるとは限らない。
- INCONSISTENT：X⊆E。正しく認定された矛盾資産ではE=∅なのでX=∅。
- menuOK：criterionがmenuに含まれ、各w∈X、各k∈menuについて投影前後の述語が一致（identityの場合は自明）。固定Bに対してmenuOK(B)が真かつX⊆BならmenuOK(X)は真（元base_menu_stable）。全基底でのmenuOKは各要求に対して十分だが、個々のXに対して必要ではない。
- role・grantは現在のactor、tick、操作、raw資産に対応する元関数で毎回確認する。宣言された発行者・内容ピン等に関する元certifyを省略して認定した扱いにはしない。

固定ポリシー・固定認定済み資産というスコープ内で、最適化後のreusableと元関数のBool値は等しい。元Verifierにおけるreusable_exact等を介して意味輸送と判定正当性も維持する。元実装が記述していない現実世界の事実やセキュリティを新たに保証するわけではない。

#### 差分条件（必要十分）

旧X、新X'、追加集合A=X'\\X、削除集合R=X\\X'。

旧PASS/FAIL資産が適用可能なら、新適用可能 ⇔ X'≠∅ ∧ A⊆E。同じEに対して削除だけなら非空性を除き包絡を再検査しなくてよい。追加時は追加部分のみを検査できる。

旧HOLD証人が両方存在するなら、新適用可能 ⇔ a∉R ∧ b∉R。古い証人が消失した場合は、新しい結論と同じHOLDでも、旧資産については失敗。

旧menuOKが成立しているなら、固定基底・固定メニュー・固定投影の下、新menuOK ⇔ Aに意味不一致の世界が存在しない（criterionがmenuに含まれることは旧条件から）。旧menuOKが失敗していた場合は単純な増分だけでは判断不可、カウンタまたは完全再計算を用いる。

### 4. 反例と境界

DeltaCounts.leanに具体例をLeanで検査：

- [(1,1),(2,2)]がPASSでも、旧PASS包絡[(1,1)]は新世界(2,2)を含まず不適格。
- [(2,2),(4,4)]がHOLDでも、旧証人(1,1),(4,4)の前者が消失し不適格。
- 空集合はPASSではなくINCONSISTENT。包含が空虚真でもPASS資産は使えない。
- 投影不一致の世界を含むようになれば、同じ判定でもmenuOKが失敗し得る。基底全体のmenuOKが偽でも、制限後の世界集合では真になる場合がある。projectionシナリオで再現。
- 時間窓・取消・権限は別条件。数学的状態が同一でも認可が失効した場合、結果をそのまま返してはならない。
- 400種類の相異なる有効証拠組合せでは、通常のコンテキストメモにヒットしない。包絡による399/400再利用とは別の概念。
- Denseな証拠取消/復活では差分更新の方が高価になる実測反例がある。

有効証拠キーの等しさは世界リストの完全な等しさに十分だが必要ではない（異なる証拠の組合せが同じ世界集合を生むことがある）。キーにハッシュを使っても完全なBool列で照合し、短いダイジェスト一致のみで保証を判断しない。

### 5. 実装と形式証明

| ファイル | 定理数 | 検証したこと |
|---|---:|---|
| [AssetPerformance.lean](proofs/AssetPerformance.lean) | 13 | 元のmenu再利用、applicable、差分条件、直接判定フラグ、抽象費用不等式 |
| [IndexedLifecycle.lean](proofs/IndexedLifecycle.lean) | 15 | Std.HashSetの正確な集合所属、世界リスト一致、menu、直接、再利用、証拠キー |
| [IndexedTrace.lean](proofs/IndexedTrace.lean) | 4 | 元関数の置換、全ActionでResult全体一致、任意の操作列 |
| [DeltaCounts.lean](proofs/DeltaCounts.lean) | 16 | 追加削除計数、ブロッカー、直接判定、適用・menu、反例 |
| [PreparedIndex.lean](proofs/PreparedIndex.lean) | 5 | 実際に保持できるデータとしての索引の同値性 |
| [PreparedTrace.lean](proofs/PreparedTrace.lean) | 4 | 保持型のポリシー索引による任意操作列の一致 |
| [UniformIndex.lean](proofs/UniformIndex.lean) | 4 | 全世界で一様な結果・全基底を覆う資産の高速経路 |
| 合計 | 61 | 全てLean 4.19.0で検証 |

新規定理の依存公理は propext、Quot.sound、Classical.choice のみ。sorryAx等なし。既存stepの全8 Actionへの同値性はIndexedTrace.stepIndexed_eqとPreparedTrace.stepPrepared_eq。任意の有限操作列のrun同値性は対応するrunの定理。既存の保証を強化しているのではなく、代替関数が既存の結果を保存することを証明している。

重要な実装発見：Leanのcurried wrapperで `let ix := ...; fun xs => ...` と書くだけでは、生成Cで索引が要求ごとに再構築され得た。保持型ではWorldIndex等の値を明示的に準備・渡し、prepare関数はnoinlineとした。生成Cの確認で準備呼出しをループ外に配置していることを確認した。ただし純粋計算がタイマー区間内で異なる位置に移動するため、ログのsetup_ns単独の値は信頼しない。全要求を含むelapsed_nsのみを主比較に用いる。

完全トレースのPreparedTraceはpolicy側の索引を保持するが資産索引は都度準備する。測定のPreparedBenchは固定認定資産の索引も保持する。したがって測定の高速化倍率を8遷移全体の倍率として報告しない。UniformIndexの4定理は追加高速経路の局所的証明であり、専用の完全トレース差替えは未実装。Python差分の可変配列実装・キャッシュ全体もLeanで端から端まで証明していない。各数学部品を証明し、測定で要求ごとの出力を独立照合した。

### 6. 計算量（理論、実測ではない）

N=基底世界数、x=現在世界数、S=証拠数、s=有効証拠数、L=各証拠許容リスト長の上限、e=資産包絡長、m=メニュー長、r=取消リスト長、b=機械語ビット数とする。比較単位は世界・IDの等値判定を一定と仮定し、述語評価・射影が非定数ならその費用を加える。Leanの一般Nat・文字列・ハッシュの費用も値サイズに依存する。

| 操作 | リスト版上界 | 代替上界・条件 |
|---|---|---|
| 世界集合の再生成 | O(Sr+NsL) | HashSet構築 O(Σ許容長)期待、要求 O(Sr+Ns)期待 |
| 包絡の適用 | O(xe) | HashSet準備O(e)、要求O(x)期待。全基底包含かつPASS/FAILなら非空だけO(1) |
| HOLD証人の存在 | O(x) | 既に維持された集合ではO(1)期待 |
| menuOK | O(m x) + 射影等 | 固定基底で真ならO(1)、そうでなければ不一致索引によるO(x)期待 |
| 直接判定 | O(x)＋各述語費用 | 2つの真偽フラグまたは維持された計数からO(1)。混在時の早期終了あり |
| 世界ビット集合 | - | 準備メモリO(S ceil(N/b))語、各完全再計算O(s ceil(N/b))語演算 |
| 完全証拠キー | O(Sr) | キー作成・ハッシュ・完全照合は少なくともSに依存（毎回O(1)ではない） |

HashSetの等式は衝突があっても正しいことを担保するが、時間の上界は実装の衝突特性に依存。最悪ケースをO(1)としない。キー保存数Kは最大min(Q,2^S)程度、キー自体O(KS)のメモリ、失効/容量制限が必要。

差分：証拠iの排除集合をD_iとし、時刻tでの世界wのblocker数をc_t(w)=Σ有効i 1[w∈D_i]とする。wが基底にありc=0であることと候補世界であることは同値。証拠の追加/解除で排除集合だけ±1し、0への／0からの遷移で直接の正負計数、資産外計数、メニュー不一致計数、証人所属を正確に更新。基底・射影・述語の固定が前提。変更対象証拠をΔとすると更新仕事量はO(Σ_{i∈Δ}|D_i|)、活動判定・キー作成や複数資産更新の費用は別に加算。負値防止と重複イベント処理が必要。Leanはリスト分解で除去数≤旧計数と更新等式を証明。Nが大きく排除集合が密なら、語単位ビット積や完全再計算が速い場合がある。

### 7. 性能の必要十分条件（抽象費用モデル）

Q=H+M、H=資産適用ヒット、M=ミス。D側準備費用S_D、R側準備費用S_R（認定含む）、D側ヒット/ミス1件費用d_H,d_M、R側ヒット費用h、R側ミス試行a、フォールバック費用fとする。コストは非負で、全ての必要な計算を含む。同じ要求ごとの実費用に置き換えれば可変費用にも一般化できる。

T_D=S_D+Hd_H+Md_M、T_R=S_R+Hh+M(a+f)。

厳密な高速化の必要十分条件：

H(d_H-h) > (S_R-S_D)+M(a+f-d_M)。

特にf=d_Mの公平条件では H(d_H-h)>(S_R-S_D)+Ma（saving_same_fallback_iffを自然数の同値式として証明）。ヒット率r=H/Q、g=d_H-hと置けば、g+a>0のとき r>((S_R-S_D)/Q+a)/(g+a)。閾値が1以上ならその費用条件では勝てない。g≤0・準備費追加非負・ミス損失非負ならヒット率100%でも厳密に勝つことはできない。コスト式自体は計算量定理ではなく、測定・費用の仮定を明示したモデル。

直接判定が保証資産の数学情報を自由に複製・学習・キャッシュできる計算モデルでは、任意の資産高速化を直接側でも実装し、同じ計算結果を出すことができる。保証資産方式が常により小さいCPU計算量になるとの一般命題は成立しない。独立発行者の認定済み情報を持つ方式と、それを持たない方式の比較は情報条件の違いであり、同じ前処理の費用に揃え、出力義務の差を明確にする必要がある。

### 8. 実験A：既存Lean実装を基準にした固定スナップショット

5負荷（公開PASS/FAIL/MIXED、追加unique、projection）×9方式×5反復×400要求＝90,000要求を、公開対象の保持方式で検証。固定ポリシーの同じ入力に対し、元directQualifiedの判定と元reusableの再利用可否を全要求で照合。毎回のrole/grant、menuOK、空集合等を含め、全一致した。初期クロージャ方式の予備実験は公開集計から除外した。認定費用1回は測定に含む（生成済み資産の発行費用は含まない）。直接構築モードは有限表現をbuildAssetで構築するが新規独立認定ではない。

保持方式の中央値（ms/400要求、5反復）：

| 負荷 | 元リスト直接 | 元リスト資産 | 索引+メモ直接 | 索引+メモ資産 | 構築+メモ |
|---|---:|---:|---:|---:|---:|
| PASS | 79.682 | 112.374 | 15.344 | 13.799 | 12.666 |
| FAIL | 3248.858 | 6401.058 | 30.755 | 38.241 | 27.046 |
| MIXED | 86.461 | 121.469 | 14.346 | 13.452 | 13.100 |
| unique | 2638.885 | 3381.627 | 563.153 | 735.785 | 554.765 |
| projection | 13.755 | 17.762 | 7.621 | 7.164 | 7.539 |

PASS/FAIL/MIXEDでは、完全な有効証拠キーにより392回ヒットし、世界集合再生成400→8。MIXEDの資産フォールバック構築200→4。uniqueでは400種類のキー、ヒット0（旧資産の適用は399回、1要求はINCONSISTENT）。projectionでは旧資産適用0、認可・投影・空集合の結果を保存。最適化前後の倍率はこの測定の同一環境内だけの参考値。元公開の絶対時間との比ではない。

### 9. 実験B：差分方式（独立Python測定）

4096世界、48証拠、1200イベント、3負荷×6方式×5反復×1200=108,000要求。集合による独立オラクルと全要求の判定・旧資産適用可否を照合。bitmap snapshot、active-maskメモ、blocker counter差分を直接と資産双方に実装。

| 負荷 | snapshot直接 | snapshot資産 | 差分直接 | 差分資産 |
|---|---:|---:|---:|---:|
| sparse_pass | 14.016 | 14.077 | 5.463 | 5.932 |
| sparse_hold | 13.585 | 14.354 | 4.839 | 6.405 |
| dense_hold | 27.090 | 23.602 | 234.104 | 231.754 |

ms/1200イベント。疎な負荷は排除世界更新9,600回、密な負荷1,228,800回。疎な変更では差分が有利、密な変更では逆転する。差分直接も顕著に改善し、資産固有の優位性とはいえない。旧資産実適用 sparse_pass 602回、sparse_hold 22回、dense_hold 3回。メモ方式の全実測・範囲・カウントは観測ZIP内の `delta_summary.csv`。

### 10. 実験C：直接側にも一様判定を認めた強化比較

固定基底が一様PASSまたはFAILの場合、非空の部分集合は同判定を維持する（UniformIndex.uniform_direct、scanQuery_eq）。全基底を包むPASS/FAIL資産も、適用については非空だけでよい（boundAppQuery_eq）。いずれも空集合分岐を維持。混合基底では直接の元述語評価へ戻る。認定と全世界の事前判定費用は測定区間内。

5負荷×8方式×5反復×400=80,000要求。全判定結果と旧資産の適用可否が元実装と一致。中央値（ms/400件、単独の別測定ラン）：

| 負荷 | 一様直接 | 一様資産 | 一様直接+メモ | 一様資産+メモ |
|---|---:|---:|---:|---:|
| PASS | 46.807 | 46.922 | 10.671 | 11.091 |
| FAIL | 472.505 | 422.543 | 39.147 | 34.940 |
| MIXED | 114.358 | 173.613 | 18.940 | 22.467 |
| unique | 613.013 | 598.559 | 638.843 | 624.431 |
| projection | 34.848 | 41.215 | 24.024 | 22.475 |

例えばuniqueでは資産再利用399回でも直接側が一様性を事前判定できるので大差は生まれない。FAILでは資産側の中央値が低いが、レンジは重複し普遍的優位性ではない。mixedでは直接が優勢。同じ測定でも方式によってメモ化が損になる場合がある。既存索引の対照4方式・全反復は観測ZIP内の `uniform/summary.csv`。公開するA/CのLean実験は延べ170,000要求、BのPython実験は別に延べ108,000要求（合計278,000要求）。初期クロージャ方式の予備実験は含めない。

### 11. 事業上の意味と推奨設計

保証資産により独立認定のコストを複数要求・用途で償却できる可能性がある。直接判定が同じ最終値を速く出せても、認定済み範囲・証人・発行者と適用の証拠・責任履歴という成果物を同時に出す義務があるとは限らない。**判定サービスの性能と、監査に再利用できる保証成果物の生産性は別の指標**。独立認定費用の削減・再現時間・証拠保全・監査人間の引継ぎを測るべきである。

推奨は二者択一ではなく、独立認定済み資産の保持と、直接判定の高速経路を併せ持つハイブリッド検証器。固定スコープであれば事前索引、基底menu安定、包含、一様判定を使用。有効証拠キーで同値計算を再利用し、疎な更新は差分、密な更新はbitmapを採用する。適用不可なら直接判定又は新規保証構築へフォールバックするが、直接判定結果を旧認定済み資産と偽らない。

商用展開では、Policy（基底・述語・投影・メニュー・証拠内容/版）および認定済み原文と結合されたキャッシュ・キー、現在の権限・時間窓・取消の再評価、原本の真正性、差分更新の原子性、事故時のキャッシュ破棄、メモリ上限、第三者検証環境を担保する。認定キャッシュの存続時間はポリシー・資産の失効条件内。資産の発行・認定・保管・再検証の費用は別途測定する。

次段階の実験：実際の商用処理件数・世界数・証拠数・変更密度・資産適用率を分けて計測。ネイティブLeanビルド、CPU固定、専用機、順序ランダム化、反復増、ピークRSS、p50/p95/p99・冷温キャッシュ、認定原本の構築費用と実運用の全トレースを含む比較。証拠取り込み、台帳書込、並列性、署名・通信費を追加。外部の最適化された同等Verifierとも比較。現段階は実環境性能、商用ROI、特許上の新規性、他社に対する固有優位性を未立証。

### 12. 実験の制約

Lean --runで測定しネイティブビルド性能ではない。同一環境の複数ジョブが一部重なるため、とりわけ中央値の小差は優劣の根拠にできない。5反復は統計的な一般化を目的としない。原データは [observed_results.zip](observed_results.zip) に収録。各実験は同じシナリオを反復した延べ要求数で、独立した多数の実案件数ではない。環境情報、SHA-256、完全な再現スクリプトを添付。

---

Copyright © 2026 AI Assurance, Inc. All rights reserved.

No patent license is granted by this publication. No copyright license is granted beyond rights required by applicable law or GitHub's Terms of Service.
