import AWGNTwoMacroLineRoutes
import AWGNSelectedMacroEnergy
import AWGNPhysicalRankOneEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum OriginData IndexedRank orthogBlocks)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 1300000 in
/-- Two bounded macros and f finite receivers. Collinear scores pay for
discarding exactly one receiver from the complete-clique count. -/
theorem rank_one_macro_limit_energy {m d f a : Nat} (ap : 0<a)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (src : Fin (f+2)→Fin a→CentroidBlock m) (rt : CentroidBlock m→Fin (f+2))
    (ret : ∀ i j,rt (src i j)=i) (mem : ∀ i j,src i j∈centroidBlocks C)
    (w : Nat→Fin (f+2)→Fin a→R)
    (w0 : ∀ t i j,0≤w t i j) (w1 : ∀ t i,finSum (w t i)=1)
    (K s : R) (s0 : 0≤s) (u : Fin (f+2)→R)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    let M := fun t (i : Fin (f+2))=>coordinates (fun j=>centroidCodeScaled X T t (src i j)) (w t i)
    (∀ i j,i≠j→∀ t,dot (M t i) (M t j)≤K) →
    (∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (s*u i*u j)) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+1:Nat):R))*(((f+1:Nat):R))-((f+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro M cap lim
  let S := fun i j=>s*u i*u j
  let I := List.finRange (f+2)
  have lc : 2≤I.length := by simp [I]
  have Sb i j (ne : i≠j) : S i j≤K :=
    limit_preserves_le _ _ _ _ (lim i j ne) (limit_const K) ⟨0,fun t _=>cap i j ne t⟩
  obtain ⟨P,sz,mm,pd,vl⟩ := pairs_rank_one_scores u S I (List.nodup_finRange _) lc s K 0 0 s0
    (by grind only) (by grind only) (fun i _ j _ _=>by dsimp [S];grind only) (fun i _ j _ ne=>Sb i j ne)
  have ZL : 0≤realListSum P (fun e=>S e.1 e.2) := by
    change 0≤(P.map (fun e=>S e.1 e.2)).foldr (·+·) 0
    grind only
  have sr : 2*(P.length:R)+((f+1:Nat):R)=((f+1:Nat):R)*((f+1:Nat):R) := by
    have E : 2*P.length+(f+1)=(f+1)*(f+1) := by simpa [I] using sz
    have F := congrArg (fun n:Nat=>(n:R)) E
    have two : ((2:Nat):R)=(2:R) := by rfl
    simpa only [natr_add,natr_mul,two] using F
  apply selected_weighted_macro_pairs_lower (k:=f+1) ap C full reg ho X hX T src rt ret mem w w0 w1 P pd
    (fun e h=>(mm e h).2.2) (by grind only) (fun e=>S e.1 e.2) ZL φ φ0 φ1
  exact fun e h=>lim _ _ (mm e h).2.2

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
