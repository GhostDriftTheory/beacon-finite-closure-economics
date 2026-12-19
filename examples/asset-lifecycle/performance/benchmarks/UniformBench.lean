/- Private synthetic measurement; only fixed Policy snapshots, not full trace timing. -/
import UniformIndex
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime IndexedLifecycle PreparedIndex UniformIndex

structure Query where
  tick : Nat
  revoked : List String
  actor : String := "auditor"
  deriving FromJson, ToJson

-- This shared function is used for both fallback and independent construction.
def buildResult (p : Policy) (xs : List World) : Verdict × Nat :=
  let a := buildAsset (xs.map (project p.projection)) (predicate p.criterion)
  (a.toAsset.verdict, finiteAssetUnits a)

structure CachedResult where
  verdict : Option Verdict
  reuse : Bool
  units : Nat

-- Every cache is reset per run. Setup and all queries are timed; input IO outside.
def runBench (p : Policy) (raw mode : String) (qs : List Query) : IO Json := do
  let start ← IO.monoNanosNow
  let indexed := mode.startsWith "idx"
  let uniform := mode.startsWith "idx_uniform"
  let asset := mode.endsWith "asset" || mode.endsWith "asset_memo"
  let memoized := mode.endsWith "memo"
  let construct := mode.endsWith "build" || mode.endsWith "build_memo"
  let wi := if indexed then some (prepareWorlds p) else none
  let mi := if indexed then some (prepareMenu p) else none
  let di := if indexed && !uniform && !asset && !construct then some (prepareDirect p) else none
  let ui := if uniform && !asset then some (prepareScan p) else none
  let cert := if asset then certify p raw else none
  let bi := if uniform then cert.map (fun c => prepareBoundApp p c.a) else none
  let ai := if indexed && !uniform then cert.map (fun c => prepareApp c.a) else none
  let mut memo : Std.HashMap (List Bool) CachedResult := {}
  let mut oldMemo : List (DirectEntry p) := []
  let mut out : List Nat := []
  let mut reuseFlags : List Bool := []
  let mut builds := 0
  let mut units := 0
  let mut contextHits := 0
  let mut directCalls := 0
  let mut worldCalls := 0
  let setup ← IO.monoNanosNow
  for q in qs do
    -- Recheck role and current authorization every time; never cache grant.
    let authorized := role p q.actor && grant p q.tick "review" q.actor raw
    let mut res : CachedResult := ⟨none,false,0⟩
    if authorized then
      if mode == "list_direct_memo" then
        let xs := match wi with | some ix => worldQuery ix q.tick q.revoked | none => worlds p q.tick q.revoked
        worldCalls := worldCalls+1
        match directMemo xs oldMemo with
        | some e =>
          contextHits := contextHits+1
          res := ⟨e.value,false,0⟩
        | none =>
          directCalls := directCalls+1
          let e : DirectEntry p := ⟨xs,directContext p xs,rfl⟩
          oldMemo := e::oldMemo
          res := ⟨e.value,false,0⟩
      else
        let key := if memoized then contextKey p q.tick q.revoked else []
        let found := if memoized then memo[key]? else none
        match found with
        | some e =>
          contextHits := contextHits+1
          res := e
        | none =>
          let xs := match wi with | some ix => worldQuery ix q.tick q.revoked | none => worlds p q.tick q.revoked
          worldCalls := worldCalls+1
          let menuGood := match mi with | some ix => menuQuery ix xs | none => menuOK p xs
          let appGood := match bi with
            | some ix => boundAppQuery ix xs
            | none => match ai,cert with
              | some ix,_ => appQuery ix xs
              | none,some c => applicableCheck xs c.a
              | _,_ => false
          if menuGood then
            if asset && appGood then
              if let some c := cert then
                res := ⟨some c.a.toAsset.verdict,true,0⟩
            else if asset || construct then
              let (v,n) := buildResult p xs
              builds := builds+1
              units := units+n
              res := ⟨some v,false,n⟩
            else
              directCalls := directCalls+1
              let v := match ui with
                | some ix => scanQuery p ix xs
                | none => match di with | some ix => directQuery ix xs | none => direct (xs.map (project p.projection)) (predicate p.criterion)
              res := ⟨some v,false,0⟩
          if memoized then
            memo := memo.insert key res
    out := code res.verdict :: out
    reuseFlags := res.reuse :: reuseFlags
  let stop ← IO.monoNanosNow
  pure (Json.mkObj [
    ("mode",toJson mode),("elapsed_ns",toJson (stop-start)),("setup_ns",toJson (setup-start)),
    ("verdicts",toJson out.reverse),("reuse_flags",toJson reuseFlags.reverse),
    ("cert_calls",toJson (if asset then 1 else 0 : Nat)),
    ("builds",toJson builds),("units",toJson units),("context_hits",toJson contextHits),
    ("direct_calls",toJson directCalls),("world_calls",toJson worldCalls)])

def modes : List String := ["idx_direct","idx_direct_memo","idx_asset","idx_asset_memo",
  "idx_uniform_direct","idx_uniform_direct_memo","idx_uniform_asset","idx_uniform_asset_memo"]

def main (args : List String) : IO UInt32 := do
  match args with
  | [policy,path,queries,reps] =>
    let p : Policy ← parseFile policy
    let raw ← IO.FS.readFile path
    let qs : List Query ← parseFile queries
    let n := reps.toNat?.getD 0
    if n == 0 then return 2
    -- Untimed reference, separately evaluates original qualification.
    let cert := certify p raw
    let expect := qs.map fun q => code (directQualified p q.tick q.actor raw (worlds p q.tick q.revoked))
    let expectReuse := qs.map fun q =>
      match cert with
      | none => false
      | some c => reusable p (worlds p q.tick q.revoked) q.tick q.actor c
    IO.println ((Json.mkObj [("oracle",toJson expect),("oracle_reuse",toJson expectReuse)]).compress)
    for r in [:n] do
      for j in [:modes.length] do
        let m := modes[(j+r)%modes.length]!
        let row ← runBench p raw m qs
        IO.println ((Json.mkObj [("rep",toJson r),("result",row)]).compress)
    return 0
  | _ => return 2
