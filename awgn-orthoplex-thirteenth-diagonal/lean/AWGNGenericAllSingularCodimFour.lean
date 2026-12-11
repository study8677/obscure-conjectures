import AWGNNinthGlobalTangentComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)


set_option maxHeartbeats 8000000 in
theorem generic_codim_four_after_triangle_two_regular {m a k : Nat} (hr : 3≤k) (mEq : m=a+(k+4))
    (Z : Nat→Fin m→Fin (a+4)→R) (U : Nat→R) (K : R)
    (hU : DivergesPositively U) (Up : ∀ t,0<U t) (hk : 0≤K)
    (Uu : ∀ t i,dot (Z t i) (Z t i)=1)
    (Ucap : ∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K)
    (φ : R→R) (hφ0 : ∀ x,0≤φ x) (hφ1 : ∀ x,1+x≤φ x)
    {V : Fin m→Fin (a+4)→R} (vu : ∀ i,dot (V i) (V i)=1)
    (vo : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (hZ : ∀ i j,RealConverges (fun t=>Z t i j) (V i j))
    {L : List (VectorBlock R (a+4))} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (conn : ∀ b∈L,ConnectedUnitBlock b) (card : C.singularCount=k+4) (reg : C.regularBlocks=[])
    (remaining : ∀ (V : Fin m→Fin (a+4)→R)
      (Z : Nat→Fin m→Fin (a+4)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (a+4))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange m) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=k+4 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
        (v : CentroidBlock m→Fin (a+4)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedEighthAfterTriangleTwoRegularShape (centroidBlocks C) (k) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
        orderedTangentEnergy φ (U t*U t) (Z t) := by
  have len := full.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
  have H := C.kept_summary.1
  have keep : countSites C.keptBlocks=a := by omega
  have cards : C.singularCount=(k)+4 := by omega
  apply all_singular_eighth_weighted_residual_reduction (by omega : 1≤k) C full reg ho keep cards
    Z hZ U hU Up K Ucap φ hφ0 hφ1 ?_ Uu
  intro Y S yl Sdiv Sp cp yu w ω v w0 ω0 wl vl mass fin heavy
  rcases weighted_eighth_independent_or_dependent_dispatch (by omega : 1≤k) C full reg ho keep
    Y yl S Sdiv Sp K cp w ω v w0 wl vl φ hφ0 hφ1 heavy with done|⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep⟩
  · exact done
  by_cases two : H.length=2
  · exact weighted_eighth_dependent_pair_dispatch C full reg ho keep cards Y yl S Sdiv Sp K hk cp w ω v w0 wl vl
      mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens two dep
  by_cases three : H.length=3
  · by_cases tc : HeavyConnected v H
    · exact weighted_eighth_connected_triangle_dispatch C full reg ho keep cards Y yl S Sdiv Sp K hk cp w ω v
        w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens three tc dep
    · exact weighted_eighth_disconnected_three_lower C full reg ho keep cards Y yl S Sdiv Sp K hk cp w ω v
        w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens three tc dep
  by_cases four : H.length=4 ∧ HeavyConnected v H
  · exact weighted_eighth_connected_four_dispatch C full reg ho keep cards Y yl S Sdiv Sp K hk cp w ω v
      w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens four.1 four.2 dep
  by_cases five : H.length=5 ∧ HeavyConnected v H
  · exact weighted_eighth_connected_five_dispatch C full reg ho keep cards Y yl S Sdiv Sp K hk cp w ω v
      w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens five.1 five.2
  obtain ⟨y,gram,u,up,unit,nonac,LL,OO,CC,hfull,hconn,hh⟩ :=
    actual_heavy_unit_geometry_four C full reg ho keep Y yl S Sdiv Sp K cp w ω v w0 wl vl mass H Hn HS hz rfl
  by_cases spanning : CC.regularBlocks=[] ∧ CC.singularBlocks.length+4=H.length ∧ 6≤H.length
  · have count : CC.singularBlocks.length+F.length=k := by omega
    have h := weighted_spanning_singular_family_lower_four C full reg ho keep Y yl S Sdiv Sp K hk cp
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac CC
      hfull hconn hh spanning.1 spanning.2.1 spanning.2.2
    simpa only [count] using h
  · by_cases H4 : H.length=4
    · let Vid := fun i : Fin H.length=>v (H.get i)
      let Vn := fun i j=>y i j/u i
      have scale i : (fun j=>u i*Vn i j)=y i := by
        funext j
        have H := AwgnFieldToolkit.div_mul_cancel (a:=y i j) (show u i≠0 by have hd:=up i;grind only)
        dsimp [Vn];grind only
      have G i j : dot (Vid i) (Vid j)=(u i*u j)*dot (Vn i) (Vn j) := by
        rw [show dot (Vid i) (Vid j)=_ from gram i j,←scale i,←scale j,dot_scale_left_real,dot_scale_right_real]
        grind only
      have dd : ¬(∀ i j,AwgnFieldProjection.Walk (AwgnFieldProjection.codeGram Vid) i j) := fun E=>four ⟨H4,E⟩
      rcases eighth_dependent_profile_census CC hfull hh hconn Vid u up G dep dd H4 with twoPairs|triangle|regPair
      · obtain ⟨A,B,am,bm,az,bz,ai,AB,oppA,oppB,cA,cB,ca,cb,relA,relB⟩ :=
          eighth_heavy_two_pair_labels (centroidBlocks C) ω v H Hn HS hz y u up gram unit nonac
            CC hfull hh twoPairs.1 twoPairs.2.1 twoPairs.2.2
        have lf : F.length=k := by omega
        have lc : (centroidBlocks C).length=4+(k) := by rw [centroid_blocks_count,card];omega
        exact eighth_weighted_two_opposite_pairs_lower C full reg ho keep Y yl S Sdiv Sp K hk cp w ω v w0
          wl vl mass fin φ hφ0 hφ1 A B F Fn am bm FS az bz fp lf ai cA cB ca cb relA relB AB oppA oppB lc
      · obtain ⟨b,bs,b3,br⟩ := triangle
        obtain ⟨A,B,am,bm,az,bz,ai,AB,l,lp,lm,lz,aff,tind⟩ :=
          eighth_heavy_triangle_singleton_labels (centroidBlocks C) ω v H Hn HS hz mass y u up gram nonac
            CC hfull hconn hh b bs b3 br
        have lf : F.length=k := by omega
        have lc : (centroidBlocks C).length=4+(k) := by rw [centroid_blocks_count,card];omega
        exact eighth_weighted_triangle_singleton_lower C full reg ho keep Y yl S Sdiv Sp K hk cp w ω v w0
          wl vl mass fin φ hφ0 hφ1 A B F Fn am bm FS az bz fp lf ai l lp lm lz aff tind AB lc
      · obtain ⟨b,bs,b2,br⟩ := regPair
        have lf : F.length=k := by omega
        exact eighth_weighted_four_heavy_two_regular_lower C full reg ho keep Y yl S Sdiv Sp K hk cp w ω v w0
          wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp lf y u up gram unit nonac CC hfull hh b bs b2 br
    · by_cases quad : H.length=5 ∧ ∃ A,CC.singularBlocks=[A] ∧ A.count=4 ∧ countSites CC.regularBlocks=1
      · obtain ⟨fh,b,bs,b4,bc⟩ := quad
        obtain ⟨A,B,am,bm,az,bz,ai,AB,l,lp,lm,lz,aff,tind⟩ :=
          eighth_heavy_four_simplex_singleton_labels (centroidBlocks C) ω v H Hn HS hz mass y u up gram nonac
            CC hfull hconn hh b bs b4 bc
        have lf : 5+F.length=(k)+4 := by omega
        have lk : F.length+1=k := by omega
        have lc : (centroidBlocks C).length=5+F.length := by rw [centroid_blocks_count,card];omega
        have res := eighth_weighted_labelled_four_simplex_singleton_lower C full reg ho keep Y yl S Sdiv Sp K hk cp w ω v w0
          wl vl mass fin φ hφ0 hφ1 A B F Fn am bm FS az bz fp rfl ai l lp lm lz aff tind AB lc
        simpa only [lk] using res
      · by_cases dual : H.length=5 ∧ ∃ A B,CC.singularBlocks=[A,B] ∧ CC.regularBlocks=[] ∧
            ((A.count=2 ∧ B.count=3) ∨ (A.count=3 ∧ B.count=2))
        · obtain ⟨fh,D,E,DE,ee,de⟩ := dual
          have data : ∃ (A : Fin 2→CentroidBlock _) (B : Fin 3→CentroidBlock _),
              (∀ i j,Fin.addCases (motive:=fun _=>CentroidBlock _) A B i=
                Fin.addCases (motive:=fun _=>CentroidBlock _) A B j→i=j) ∧
              (∀ i j,dot (v (A i)) (v (B j))=0) ∧
              CentroidSimplexData (centroidBlocks C) ω v A ∧ CentroidSimplexData (centroidBlocks C) ω v B := by
            rcases de with ⟨d2,e3⟩|⟨d3,e2⟩
            · exact eighth_heavy_two_simplex_labels (a:=1) (b:=2) (centroidBlocks C) ω v H Hn HS hz mass
                y u up gram nonac CC hfull hconn hh D E DE ee d2 e3
            · obtain ⟨B,A,inj,orth,bD,aD⟩ := eighth_heavy_two_simplex_labels (a:=2) (b:=1)
                (centroidBlocks C) ω v H Hn HS hz mass y u up gram nonac CC hfull hconn hh D E DE ee d3 e2
              exact ⟨A,B,addCases_swap_injective B A inj,
                fun i j=>(AwgnFieldProjection.dot_comm _ _).trans (orth j i),aD,bD⟩
          obtain ⟨A,B,inj,orth,⟨am,az,l,lp,lm,lz,aff,tind⟩,⟨bm,bz,b,bp,bm1,bz1,affB,tindB⟩⟩ := data
          have lk : F.length+1=k := by omega
          have lc : (centroidBlocks C).length=5+F.length := by rw [centroid_blocks_count,card];omega
          have res := eighth_weighted_labelled_pair_triangle_lower C full reg ho keep Y yl S Sdiv Sp K hk cp w ω v w0
            wl vl mass fin φ hφ0 hφ1 A B F Fn am bm FS az bz fp rfl inj
            l lp lm lz aff tind b bp bm1 bz1 affB tindB orth lc
          simpa only [lk] using res
        · by_cases sq : H.length=5 ∧ ∃ A B D,CC.singularBlocks=[A,B] ∧ A.count=2 ∧ B.count=2 ∧
              CC.regularBlocks=[D] ∧ D.count=1
          · obtain ⟨H5,A,B,D,AB,a2,b2,DD,d1⟩ := sq
            have rank : countSites C.singularTails=a := by
              have p := C.kept_summary.1
              have p0 := C.split_cardinalities.1
              have T : countSites C.regularBlocks=0 := by rw [reg];rfl
              omega
            exact weighted_eighth_two_pairs_singleton_lower C full reg ho cards rank Y yl S Sdiv Sp K hk cp
              w ω v w0 wl vl mass fin H F Hn Fn HS FS hz fp H5 lens y u up gram unit nonac CC hfull hh
              A B D AB a2 b2 DD d1 φ hφ0 hφ1
          · by_cases p3 : H.length=5 ∧ ∃ A,CC.singularBlocks=[A] ∧ A.count=2 ∧ countSites CC.regularBlocks=3
            · obtain ⟨H5,A0,Aeq,a2,rc⟩ := p3
              obtain ⟨A,B,ah,bh,inj,ba,VI,off,AB,opp,c,cp0,oppA⟩ :=
                eighth_pair_three_regular_labels H Hn v y u up gram unit nonac CC hfull hh A0 Aeq a2 rc
              let k0 := F.length-1
              have fLen : F.length=k0+1 := by dsimp [k0];omega
              have kEq : k0+2=k := by dsimp [k0];omega
              have lc : (centroidBlocks C).length=5+(k0+1) := by rw [centroid_blocks_count,card,←fLen];omega
              have res := weighted_eighth_labelled_pair_three_regular_lower C full reg ho keep Y yl S Sdiv Sp K hk cp
                w ω v w0 wl vl mass fin φ hφ0 hφ1 A B F Fn (fun i=>HS (ah i)) (fun i=>HS (bh i)) FS
                (fun i=>hz _ (ah i)) (fun i=>hz _ (bh i)) fp fLen (fun i j e=>inj e)
                opp c cp0 oppA VI off AB lc
              simpa only [kEq] using res
            · by_cases t2 : H.length=5 ∧ ∃ A,CC.singularBlocks=[A] ∧ A.count=3 ∧ countSites CC.regularBlocks=2
              · obtain ⟨H5,A0,Aeq,a3,rc⟩ := t2
                obtain ⟨A,B,am,bm,az,bz,inj,AB,VI,off,l,lp,lm,lz,aff,tind⟩ :=
                  eighth_heavy_triangle_two_regular_labels (centroidBlocks C) ω v H Hn HS hz mass
                    y u up gram nonac CC hfull hconn hh A0 Aeq a3 rc
                let k0 := F.length-1
                have fLen : F.length=k0+1 := by dsimp [k0];omega
                have kEq : k0+2=k := by dsimp [k0];omega
                have lc : (centroidBlocks C).length=5+(k0+1) := by rw [centroid_blocks_count,card,←fLen];omega
                have res := weighted_eighth_labelled_triangle_two_regular_lower C full reg ho keep Y yl S Sdiv Sp K hk cp
                  w ω v w0 wl vl mass fin φ hφ0 hφ1 A B F Fn am bm FS az bz fp fLen (fun i j e=>inj e)
                  l lp lm lz aff tind VI off AB lc
                simpa only [kEq] using res
              · exact remaining V Y S Sdiv Sp yu cp vu vo yl L O C full ho conn card reg w ω v w0 wl vl mass fin
                  ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,by omega,hu,dep,four,five,y,gram,u,up,unit,nonac,LL,OO,CC,hfull,hconn,hh,
                    spanning,quad,dual,sq,p3,t2⟩


set_option maxHeartbeats 8000000 in
theorem generic_codim_four_to_exact_tall_residual {m a k : Nat} (hr : 3≤k) (mEq : m=a+(k+4))
    (Z : Nat→Fin m→Fin (a+4)→R) (U : Nat→R) (K : R)
    (hU : DivergesPositively U) (Up : ∀ t,0<U t) (hk : 0≤K)
    (Uu : ∀ t i,dot (Z t i) (Z t i)=1)
    (Ucap : ∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K)
    (φ : R→R) (hφ0 : ∀ x,0≤φ x) (hφ1 : ∀ x,1+x≤φ x)
    {V : Fin m→Fin (a+4)→R} (vu : ∀ i,dot (V i) (V i)=1)
    (vo : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (hZ : ∀ i j,RealConverges (fun t=>Z t i j) (V i j))
    {L : List (VectorBlock R (a+4))} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (conn : ∀ b∈L,ConnectedUnitBlock b) (card : C.singularCount=k+4) (reg : C.regularBlocks=[])
    (remaining : ∀ (V : Fin m→Fin (a+4)→R)
      (Z : Nat→Fin m→Fin (a+4)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (a+4))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange m) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=k+4 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
        (v : CentroidBlock m→Fin (a+4)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedEighthExactTallResidual (centroidBlocks C) (k) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
        orderedTangentEnergy φ (U t*U t) (Z t) := by
  apply generic_codim_four_after_triangle_two_regular hr mEq Z U K hU Up hk Uu Ucap φ hφ0 hφ1 vu vo hZ C full ho conn card reg
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin shape
  exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg
    w ω v w0 wl vl mass fin (eighth_reduce_to_exact_tall_shape _ _ ω v shape)


set_option maxHeartbeats 8000000 in
theorem generic_codim_four_after_six_three_pairs {m a k : Nat} (hr : 3≤k) (mEq : m=a+(k+4))
    (Z : Nat→Fin m→Fin (a+4)→R) (U : Nat→R) (K : R)
    (hU : DivergesPositively U) (Up : ∀ t,0<U t) (hk : 0≤K)
    (Uu : ∀ t i,dot (Z t i) (Z t i)=1)
    (Ucap : ∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K)
    (φ : R→R) (hφ0 : ∀ x,0≤φ x) (hφ1 : ∀ x,1+x≤φ x)
    {V : Fin m→Fin (a+4)→R} (vu : ∀ i,dot (V i) (V i)=1)
    (vo : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (hZ : ∀ i j,RealConverges (fun t=>Z t i j) (V i j))
    {L : List (VectorBlock R (a+4))} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (conn : ∀ b∈L,ConnectedUnitBlock b) (card : C.singularCount=k+4) (reg : C.regularBlocks=[])
    (remaining : ∀ (V : Fin m→Fin (a+4)→R)
      (Z : Nat→Fin m→Fin (a+4)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (a+4))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange m) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=k+4 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
        (v : CentroidBlock m→Fin (a+4)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedEighthAfterThreePairsResidual (centroidBlocks C) (k) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
        orderedTangentEnergy φ (U t*U t) (Z t) := by
  apply generic_codim_four_to_exact_tall_residual hr mEq Z U K hU Up hk Uu Ucap φ hφ0 hφ1 vu vo hZ C full ho conn card reg
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,lo,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,profiles⟩ := res
  rcases profiles with ⟨six,three,none,two⟩|leftover
  · have keep : countSites C.keptBlocks=a := by
      have len := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
      have J := C.kept_summary.1
      omega
    have kEq : F.length+2=k := by omega
    have A := weighted_eighth_three_opposite_pairs_lower C full reg ho keep Z hZ U hU Up K hk Ucap
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac
      CC fo Cnn OOr none six three two
    simpa only [kEq] using A
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,lo,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,leftover⟩


set_option maxHeartbeats 8000000 in
theorem generic_codim_four_after_seven_three_pairs_singleton {m a k : Nat} (hr : 3≤k) (mEq : m=a+(k+4))
    (Z : Nat→Fin m→Fin (a+4)→R) (U : Nat→R) (K : R)
    (hU : DivergesPositively U) (Up : ∀ t,0<U t) (hk : 0≤K)
    (Uu : ∀ t i,dot (Z t i) (Z t i)=1)
    (Ucap : ∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K)
    (φ : R→R) (hφ0 : ∀ x,0≤φ x) (hφ1 : ∀ x,1+x≤φ x)
    {V : Fin m→Fin (a+4)→R} (vu : ∀ i,dot (V i) (V i)=1)
    (vo : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (hZ : ∀ i j,RealConverges (fun t=>Z t i j) (V i j))
    {L : List (VectorBlock R (a+4))} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (conn : ∀ b∈L,ConnectedUnitBlock b) (card : C.singularCount=k+4) (reg : C.regularBlocks=[])
    (remaining : ∀ (V : Fin m→Fin (a+4)→R)
      (Z : Nat→Fin m→Fin (a+4)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (a+4))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange m) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=k+4 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
        (v : CentroidBlock m→Fin (a+4)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedEighthAfterSevenThreePairsSingletonResidual (centroidBlocks C) (k) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
        orderedTangentEnergy φ (U t*U t) (Z t) := by
  apply generic_codim_four_after_six_three_pairs hr mEq Z U K hU Up hk Uu Ucap φ hφ0 hφ1 vu vo hZ C full ho conn card reg
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,lo,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,profiles⟩ := res
  rcases profiles with h6|⟨sev,three,D,sh,d1,two⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,lo,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,h6⟩
  · have keep : countSites C.keptBlocks=a := by
      have len := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
      have J := C.kept_summary.1
      omega
    have kEq : F.length+3=k := by omega
    have A := weighted_eighth_three_pairs_singleton_lower C full reg ho keep Z hZ U hU Up K hk Ucap
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac
      CC fo Cnn OOr D sh d1 sev three two
    simpa only [kEq] using A


set_option maxHeartbeats 8000000 in
theorem generic_codim_four_to_last_two_pairs_two_regular {m a k : Nat} (hr : 3≤k) (mEq : m=a+(k+4))
    (Z : Nat→Fin m→Fin (a+4)→R) (U : Nat→R) (K : R)
    (hU : DivergesPositively U) (Up : ∀ t,0<U t) (hk : 0≤K)
    (Uu : ∀ t i,dot (Z t i) (Z t i)=1)
    (Ucap : ∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K)
    (φ : R→R) (hφ0 : ∀ x,0≤φ x) (hφ1 : ∀ x,1+x≤φ x)
    {V : Fin m→Fin (a+4)→R} (vu : ∀ i,dot (V i) (V i)=1)
    (vo : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (hZ : ∀ i j,RealConverges (fun t=>Z t i j) (V i j))
    {L : List (VectorBlock R (a+4))} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (conn : ∀ b∈L,ConnectedUnitBlock b) (card : C.singularCount=k+4) (reg : C.regularBlocks=[])
    (remaining : ∀ (V : Fin m→Fin (a+4)→R)
      (Z : Nat→Fin m→Fin (a+4)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (a+4))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange m) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=k+4 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
        (v : CentroidBlock m→Fin (a+4)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedEighthAfterPairTriangleRegularResidual (centroidBlocks C) (k) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
        orderedTangentEnergy φ (U t*U t) (Z t) := by
  apply generic_codim_four_after_seven_three_pairs_singleton hr mEq Z U K hU Up hk Uu Ucap φ hφ0 hφ1 vu vo hZ C full ho conn card reg
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,lo,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,profiles⟩ := res
  obtain ⟨six,A,B,eq,h⟩ := profiles
  rcases h with both|⟨sizes,r1⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,lo,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,six,A,B,eq,both⟩
  · have keep : countSites C.keptBlocks=a := by
      have len := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
      have J := C.kept_summary.1
      omega
    have kEq : F.length+2=k := by omega
    have pos (D : VectorBlock R 4) (d : D∈CC.regularBlocks) : 0<D.count :=
      (Cnn _ (CC.whole_reorder.symm.subset (List.mem_append_left _ d))).nonempty
    have regularOne : ∃ D,CC.regularBlocks=[D] ∧ D.count=1 := by
      generalize eqR : CC.regularBlocks=LR at r1 pos
      cases LR with
      | nil => simp [countSites] at r1
      | cons D LR =>
        have dp := pos D List.mem_cons_self
        simp only [countSites] at r1
        have T := AwgnFieldProjection.regular_empty_of_zero_sites LR
          (fun d hd=>pos d (List.mem_cons_of_mem _ hd)) (by omega)
        subst LR
        exact ⟨D,rfl,by omega⟩
    obtain ⟨D,de,d1⟩ := regularOne
    have L := weighted_eighth_pair_triangle_singleton_lower C full reg ho keep Z hZ U hU Up K hk Ucap
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac
      CC fo Cnn OOr D de d1 six A B eq sizes
    simpa only [kEq] using L


set_option maxHeartbeats 8000000 in
theorem all_singular_codimension_four_lower {m a k : Nat} (hr : 3≤k) (mEq : m=a+(k+4))
    (Z : Nat→Fin m→Fin (a+4)→R) (U : Nat→R) (K : R)
    (hU : DivergesPositively U) (Up : ∀ t,0<U t) (hk : 0≤K)
    (Uu : ∀ t i,dot (Z t i) (Z t i)=1)
    (Ucap : ∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K)
    (φ : R→R) (hφ0 : ∀ x,0≤φ x) (hφ1 : ∀ x,1+x≤φ x)
    {V : Fin m→Fin (a+4)→R} (vu : ∀ i,dot (V i) (V i)=1)
    (vo : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (hZ : ∀ i j,RealConverges (fun t=>Z t i j) (V i j))
    {L : List (VectorBlock R (a+4))} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (conn : ∀ b∈L,ConnectedUnitBlock b) (card : C.singularCount=k+4) (reg : C.regularBlocks=[])
    : ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((k:Nat):R)*((k:Nat):R)-((k:Nat):R))-ε≤
        orderedTangentEnergy φ (U t*U t) (Z t) := by
  apply generic_codim_four_to_last_two_pairs_two_regular hr mEq Z U K hU Up hk Uu Ucap φ hφ0 hφ1 vu vo hZ C full ho conn card reg
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,lo,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,six,A,B,eq,a2,b2,dr⟩ := res
  have keep : countSites C.keptBlocks=a := by
    have L := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at L
    have J := C.kept_summary.1
    omega
  have kEq : F.length+2=k := by omega
  have H := weighted_eighth_two_pairs_two_regular_lower C full reg ho keep Z hZ U hU Up K hk Ucap
    w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp y u up gram nonac CC fo Cnn OOr A B eq a2 b2 dr
  simpa only [kEq] using H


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
