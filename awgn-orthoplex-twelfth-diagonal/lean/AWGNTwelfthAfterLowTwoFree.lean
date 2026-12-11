import AWGNTenthAfterLowTwoFree
import AWGNTwelfthAfterSingleSimplexLowHeight

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)



set_option maxHeartbeats 13500000 in
theorem twelfth_diagonal_reduce_after_low_two_free {r : Nat} (hr : 5≤r)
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
        (¬(B.q=2 ∧ B.b=0)) →
        (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply twelfth_diagonal_reduce_after_single_simplex_low_height hr X T K hT ht hk hu cap φ hφ0 hφ1 (remaining6:=remaining6)
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,_dep,_c4,_c5,y,gram,u,up,_unit,nonac,LL,OO,CC,fo,Cnn,OOr,_nsp,multi⟩ := res
  have keep : countSites C.keptBlocks=r+5 := by
    have M := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at M
    have V := C.kept_summary.1
    omega
  have key : F.length+H.length-5=r-2 := by omega
  have lb := weighted_tenth_low_multisimplex_reduce_to_dependent C full reg ho keep Z hZ U hU Up K hk Ucap
    w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac CC fo Cnn OOr
    multi hi (fun σ ss B P dep=>by
      let y := fun i j=>v (B.F i) j/ω (B.F i)
      have yl i j : RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (y i j) :=
        limit_along_strict_steps _ _ (fin _ (B.fm i) (B.fp i) j) σ ss
      by_cases easy : B.q=2 ∧ B.b=0
      · have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
        have result := B.two_free_opposed_terminal easy.1 easy.2 hi P dep hk sp y yl
        let ix : Fin B.q := ⟨0,by have m:=B.multi;omega⟩
        let α : Fin (B.k ix+1)→R := fun j=>if j=0 then 1 else 0
        have αp j : 0≤α j := by dsimp [α];split <;> grind only
        have αm : finSum α=1 := by
          unfold α
          rw [AwgnFieldProjection.finSum_single (fun _=>1)]
        obtain ⟨τ,_ts,E⟩ := one_macro_terminal_tangent_energy C full reg ho
          (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
          (B.A ix) B.F (B.am ix) B.fm (fun i j=>Ne.symm (B.fa j ix i)) B.fi (fun _=>α) (fun _=>αp) (fun _=>αm)
          φ hφ0 hφ1 result
        exact ⟨τ,E⟩
      · have out := remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg hl hi key ω v σ ss B P dep easy yl
        simpa only [key] using out)
  simpa only [key] using lb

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
