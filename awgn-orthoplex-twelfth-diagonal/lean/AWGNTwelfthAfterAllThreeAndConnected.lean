import AWGNTenthAfterAllThreeAndConnected
import AWGNTwelfthCodimReduction

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)



set_option maxHeartbeats 8000000 in
theorem twelfth_diagonal_reduce_after_all_three_and_connected {r : Nat} (hr : 5≤r)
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
      ∀ (w : Nat→CentroidBlock (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→R) (ω : CentroidBlock (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→R)
        (v : CentroidBlock (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedTenthAfterAllThreeAndConnected (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply twelfth_diagonal_reduce_to_codim_five_or_six hr X T K hT ht hk hu cap φ hφ0 hφ1 (remaining6:=remaining6)
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg
  have len := full.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
  have H := C.kept_summary.1
  have keep : countSites C.keptBlocks=r+5 := by omega
  have cards : C.singularCount=(r-2)+5 := by omega
  apply all_singular_tenth_weighted_residual_reduction (by omega : 1≤r-2) C full reg ho keep cards
    Z hZ U hU Up K Ucap φ hφ0 hφ1 ?_ Uu
  intro Y S yl Sdiv Sp cp yu w ω v w0 ω0 wl vl mass fin heavy
  rcases weighted_tenth_independent_or_dependent_dispatch (by omega : 1≤r-2) C full reg ho keep
    Y yl S Sdiv Sp K cp w ω v w0 wl vl φ hφ0 hφ1 heavy with done|⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep⟩
  · exact done
  by_cases two : H.length=2
  · exact weighted_tenth_dependent_pair_dispatch C full reg ho keep cards Y yl S Sdiv Sp K hk cp
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens two dep
  by_cases three : H.length=3
  · by_cases con : HeavyConnected v H
    · exact weighted_tenth_connected_triangle_dispatch C full reg ho keep cards Y yl S Sdiv Sp K hk cp
        w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens three con dep
    · exact weighted_tenth_disconnected_three_lower C full reg ho keep cards Y yl S Sdiv Sp K hk cp
        w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens three con dep
  by_cases c4 : H.length=4 ∧ HeavyConnected v H
  · exact weighted_tenth_connected_four_dispatch C full reg ho keep cards Y yl S Sdiv Sp K hk cp
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens c4.1 c4.2 dep
  by_cases c5 : H.length=5 ∧ HeavyConnected v H
  · exact weighted_tenth_connected_five_dispatch C full reg ho keep cards Y yl S Sdiv Sp K hk cp
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens c5.1 c5.2 dep
  obtain ⟨y,gram,u,up,unit,nonac,LL,OO,CC,hfull,hconn,hh⟩ :=
    actual_heavy_unit_geometry_five C full reg ho keep Y yl S Sdiv Sp K cp w ω v w0 wl vl mass H Hn HS hz rfl
  by_cases spanning : CC.regularBlocks=[] ∧ CC.singularBlocks.length+5=H.length ∧ 6≤H.length
  · have count : CC.singularBlocks.length+F.length=r-2 := by omega
    have low := weighted_spanning_singular_family_lower_five C full reg ho keep Y yl S Sdiv Sp K hk cp
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac CC
      hfull hconn hh spanning.1 spanning.2.1 spanning.2.2
    simpa only [count] using low
  · have cnt := (AwgnFieldProjection.origin_flatten_length OO).symm.trans hfull.length_eq
    rw [List.length_finRange] at cnt
    have nsp : ¬(CC.regularBlocks=[] ∧ CC.singularBlocks.length+5=countSites LL ∧ 6≤countSites LL) := by
      simpa only [cnt] using spanning
    have inv := AwgnFieldProjection.codim_five_tall_nonspanning_inventory CC hh
      (fun b bm=>(hconn b bm).nonempty) nsp
    have hi : H.length≤9 := by
      rcases inv with lo|⟨e,_⟩|⟨n,_⟩ <;> omega
    exact remaining V Y S Sdiv Sp yu cp vu vo yl L O C full ho conn card reg w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,by omega,hi,dep,c4,c5,y,gram,u,up,unit,nonac,LL,OO,CC,hfull,hconn,hh,spanning⟩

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
