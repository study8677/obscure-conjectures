import AWGNDynamicSelectedMacroEnergy
import AWGNTwoMacroLineEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 3900000 in
theorem rank_one_dynamic_macro_energy {m d f a : Nat} (ap : 0<a)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (src : Fin (f+2)→Fin a→CentroidBlock m) (rt : CentroidBlock m→Fin (f+2))
    (ret : ∀ i j,rt (src i j)=i) (mem : ∀ i j,src i j∈centroidBlocks C)
    (w : Nat→Fin (f+2)→Fin a→R)
    (w0 : ∀ t i j,0≤w t i j) (w1 : ∀ t i,finSum (w t i)=1)
    (K : R) (s η ζ : Nat→R) (u : Nat→Fin (f+2)→R)
    (s0 : ∀ t,0≤s t) (η0 : ∀ t,0≤η t) (ηh : ∀ t,η t≤1/2)
    (ηL : RealConverges η 0) (ζL : RealConverges ζ 0)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    let M := fun t (i : Fin (f+2))=>coordinates (fun j=>centroidCodeScaled X T t (src i j)) (w t i)
    (∀ i j,i≠j→∀ t,dot (M t i) (M t j)≤K) →
    (∀ i j,i≠j→∀ t,s t*u t i*u t j-η t*(s t*realAbs (u t i)*realAbs (u t j))-ζ t≤dot (M t i) (M t j)) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+1:Nat):R))*(((f+1:Nat):R))-((f+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  intro M cap lower
  let S := fun t i j=>dot (M t i) (M t j)
  let I := List.finRange (f+2)
  have lc : 2≤I.length := by simp [I]
  have Q t := pairs_rank_one_scores (u t) (S t) I (List.nodup_finRange _) lc
    (s t) K (η t) (ζ t) (s0 t) (η0 t) (ηh t) (fun i _ j _ ne=>lower i j ne t)
    (fun i _ j _ ne=>cap i j ne t)
  let P := fun t=>Classical.choose (Q t)
  have Pspec t := Classical.choose_spec (Q t)
  have ct t : 2*(P t).length+(f+1)=(f+1)*(f+1) := by simpa [I,P] using (Pspec t).1
  have pl t : (P t).length=(P 0).length := by
    have H := ct t
    have J := ct 0
    omega
  have count t : 4*((((f+1:Nat):R))*(((f+1:Nat):R))-((f+1:Nat):R))≤8*((P t).length:R) := by
    have F := congrArg (fun n:Nat=>(n:R)) (ct t)
    have two : ((2:Nat):R)=(2:R) := by rfl
    simp only [natr_add,natr_mul,two] at F
    grind only
  have eL : RealConverges (fun t=>((P 0).length:R)*(η t*(2*(K+ζ t))+ζ t)) 0 := by
    have H := limit_mul _ _ _ _ (limit_const (2:R)) (limit_add _ _ _ _ (limit_const K) ζL)
    have J := limit_add _ _ _ _ (limit_mul _ _ _ _ ηL H) ζL
    simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add] using limit_mul _ _ _ _
      (limit_const ((P 0).length:R)) J
  apply eventual_selected_weighted_macro_pairs_lower (k:=f+1) ap C full reg ho X hX T src rt ret mem w w0 w1
    P (fun t=>(Pspec t).2.2.1) (fun t e h=>((Pspec t).2.1 e h).2.2) count φ φ0 φ1
  intro δ dp
  obtain ⟨N,H⟩ := eL δ dp
  refine ⟨N,fun t ht=>?_⟩
  have B := (Pspec t).2.2.2
  change -(((P t).length:R)*(η t*(2*(K+ζ t))+ζ t))≤((P t).map (fun e=>S t e.1 e.2)).foldr (·+·) 0 at B
  rw [pl t] at B
  have J := (H t ht).1
  exact AwgnFieldToolkit.le_trans (by grind only) B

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
