import AWGNSeventhAfterFourRegularTwo
import AWGNCodimThreeAfterThreeHeavy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock
  orthogBlocks swapPivot swap_self)


set_option maxHeartbeats 3900000 in
theorem all_singular_codim_three_reduce_past_four_regular_two {m a k : Nat} (hk3 : 3≤k) (sites : m=a+k+3)
    (X : Nat→Fin m→Fin (a+3)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (input : AllSingularCodimThreeInput (k:=k) X)
    (remaining : ∀ (V : Fin m→Fin (a+3)→R)
      (Z : Nat→Fin m→Fin (a+3)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (a+3))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange m) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
        C.singularCount=k+3 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
        (v : CentroidBlock m→Fin (a+3)→R),
        (∀ t B,0≤w t B) → (∀ B∈centroidBlocks C,0≤ω B) →
        (∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B)) →
        (∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*U t*B.center Z t j) (v B j)) →
        (∀ B∈centroidBlocks C,ω B+coordSize (v B)=1) →
        (∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>U t*B.center Z t j) (v B j/ω B)) →
        WeightedSixthAfterRegularTwoResidual (centroidBlocks C) k ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply all_singular_codim_three_reduce_past_three_heavy hk3 sites X T K hT ht hk hu cap φ hφ0 hφ1 input
  intro V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg w ω v w0 ω0 hw hv mass finite res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep,noConn⟩ := res
  have forward (co : 5≤H.length ∨ ∃ four:H.length=4,FourHeavyCoreShape v H four) :=
    remaining V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg w ω v w0 ω0 hw hv mass finite
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep,co⟩
  by_cases four : H.length=4
  · have cnt := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at cnt
    have Kc := C.kept_summary.1
    have KC : countSites C.keptBlocks=a := by omega
    obtain ⟨y,g,u,up,unit,nonac,L0,O0,C0,OC,cn,OO,rtype⟩ :=
      actual_four_heavy_unit_geometry C full reg ho KC Y hY T hT ht K cu w ω v w0 hw hv mass H Hn HS hz
        four (fun h=>noConn ⟨four,h⟩)
    rcases rtype with z|⟨sn,A,SA,z⟩
    · exact forward (Or.inr ⟨four,y,g,u,up,unit,nonac,L0,O0,C0,OC,cn,OO,Or.inl z⟩)
    · rcases z with ⟨a3,B,SB,b1⟩|⟨a2,Q⟩
      · exact forward (Or.inr ⟨four,y,g,u,up,unit,nonac,L0,O0,C0,OC,cn,OO,Or.inr ⟨sn,A,SA,a3,B,SB,b1⟩⟩)
      · have rg2 : countSites C0.regularBlocks=2 := by
          rcases Q with ⟨B,SB,b2⟩|⟨B,D,SR,b1,d1⟩
          · simp [SB,countSites,b2]
          · simp [SR,countSites,b1,d1]
        have lens' : F.length=k-1 := by
          have J : 4+F.length=k+3 := by simpa only [four] using lens
          omega
        have natEq : (k-1)+1=k := by omega
        have H := weighted_four_heavy_two_regular_lower C full reg ho KC Y hY T hT ht K hk cu w ω v w0 hw hv
          mass finite φ hφ0 hφ1 H F Hn Fn HS FS hz fp four lens' y u up g unit nonac C0 OC OO A SA a2 rg2
        simpa only [natEq] using H
  · exact forward (Or.inl (by omega))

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
