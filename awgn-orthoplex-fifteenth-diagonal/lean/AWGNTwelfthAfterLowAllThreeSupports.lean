import AWGNTenthAfterLowAllThreeSupports
import AWGNTwelfthAfterLowThreeTwoSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent coordinates)

private theorem low_three_target_budget {q b h f r : Nat}
    (hq : q=3) (hi : h≤6) (m : 2*q+b≤h) (key : f+h-5=r-2) : f+1=r-2 := by omega

private theorem guarded_low_three_target_budget {q b h f r : Nat}
    (hq : q=3) (hi : h≤6) (m : 2*q+b≤h) (key : f+h-5=r-2) : f+1=r-2 := by omega

private theorem guarded_low_two_census {q b h : Nat} (ne : q≠3) (a : 2≤q) (m : 2*q+b≤h) (u : h≤6) : q=2 := by omega

set_option maxHeartbeats 13500000 in
theorem twelfth_diagonal_reduce_after_low_all_three_supports {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining6 : TwelfthRemainingSix r K φ)
    (remaining : ∀ (V : Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R)
      (Z : Nat→Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+3 → C.regularBlocks=[] →
      ∀ {h f : Nat}, (4≤h) → (h≤6) → (f+h-5=r-2) →
      ∀ (ω : CentroidBlock (r+r+8)→R) (v : CentroidBlock (r+r+8)→Fin (r+10)→R)
        (σ : Nat→Nat), AwgnBisection.StrictSteps σ →
        ∀ (B : TenthLowFamilyLabels (n:=r+5) (f:=f) (centroidBlocks C) ω v h)
          (P : TenthVariableSimplexFrame (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t))
            (fun t=>(1:R)/U (σ t)) K B.A ω v B.l), B.dependent P →
        B.q=2 → 0<B.b →
        (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply twelfth_diagonal_reduce_after_low_three_two_support hr X T K hT ht hk hu cap φ hφ0 hφ1 (remaining6:=remaining6)
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg h f hl hi key ω v σ ss B P dep exclude yl route
  let y := fun i j=>v (B.F i) j/ω (B.F i)
  by_cases hq : B.q=3
  · have eq := guarded_low_three_target_budget hq hi B.min_count key
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    obtain ⟨I,c,Ii,Iz,cp,cz⟩ := route hq
    have result := B.triple_positive_terminal hq P I Ii Iz c cp cz hk sp y yl
    let l := I 0
    let α : Fin (B.k l+1)→R := fun j=>if j=0 then 1 else 0
    have α0 j : 0≤α j := by dsimp [α];split <;> grind only
    have α1 : finSum α=1 := by unfold α;rw [AwgnFieldProjection.finSum_single (fun _=>1)]
    obtain ⟨τ,_,E⟩ := one_macro_terminal_tangent_energy C full reg ho
      (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
      (B.A l) B.F (B.am l) B.fm (fun i j=>Ne.symm (B.fa j _ i)) B.fi (fun _=>α) (fun _=>α0) (fun _=>α1)
      φ hφ0 hφ1 result
    exact ⟨τ,by simpa only [eq] using E⟩
  · have q2 : B.q=2 := guarded_low_two_census hq B.multi B.min_count hi
    have pos : 0<B.b := by
      cases h : B.b
      · exact False.elim (exclude ⟨q2,h⟩)
      · omega
    exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg hl hi key ω v σ ss B P dep q2 pos yl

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
