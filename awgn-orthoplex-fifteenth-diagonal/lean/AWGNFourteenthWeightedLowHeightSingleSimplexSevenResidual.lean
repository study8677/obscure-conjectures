import AWGNFourteenthActualSingleSimplexLowHeightSevenResidual
import AWGNActualSingularFamilyIndependentRegularFiveSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock)

set_option maxHeartbeats 7000000 in
theorem weighted_fourteenth_low_height_single_simplex_lowerSevenResidual {m n h f : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+7)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i) (len : HH.length=h) (fl : FF.length=f)
    (y : Fin h→Fin 7→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 7)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (B : VectorBlock R 7) (Bsing : C₀.singularBlocks=[B]) (Bpos : 2≤B.count)
    (count : B.count+countSites C₀.regularBlocks=HH.length) (small : HH.length≤8) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+HH.length-7:Nat):R))*(((f+HH.length-7:Nat):R))-((f+HH.length-7:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  let b := countSites C₀.regularBlocks
  let a := B.count-1
  let d :=7-(a+b)
  have size : a+d+b=7 := by
    dsimp [a,b,d];omega
  have target : 1+f-d=f+HH.length-7 := by
    dsimp [a,b,d];omega
  obtain ⟨D,dm,dz,A0,am0,az0,da0,ed0,dis0,ai0,orth0,l0,lp0,lm0,lz0,aff0,ei0,di,dind,doff⟩ :=
    actual_singular_family_local_tails_with_regular_fiveSevenResidual (centroidBlocks C) HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO (show countSites C₀.regularBlocks=b from rfl)
  let j : Fin C₀.singularBlocks.length := ⟨0,by rw [Bsing];exact Nat.zero_lt_succ _⟩
  have e : ∀ j' : Fin C₀.singularBlocks.length,C₀.singularBlocks.get j'=B := by
    generalize C₀.singularBlocks=L at Bsing ⊢
    subst L
    intro j'
    exact List.mem_singleton.mp (([B]).get_mem j')
  have Cj : (C₀.singularBlocks.get j).count=B.count := by rw [e j]
  have eq : (C₀.singularBlocks.get j).count-1+1=a+1 := by rw [Cj]
  let J := fun i : Fin (a+1)=>Fin.cast eq.symm i
  let A := fun i=>A0 j (J i)
  let l := fun i=>l0 j (J i)
  have am i : A i∈centroidBlocks C := am0 j (J i)
  have az i : ω (A i)=0 := az0 j (J i)
  have aa : Function.Injective A := fun i k h=>Fin.ext (congrArg (fun i : Fin ((C₀.singularBlocks.get j).count-1+1)=>i.val) (ai0 j h))
  have ad i k : D i≠A k := da0 i j (J k)
  have ed i k : dot (v (A i)) (v (D k))=0 := ed0 j (J i) k
  have lp i : 0<l i := lp0 j (J i)
  have lm : finSum l=1 := (cast_fin_sum eq.symm _).trans (lm0 j)
  have lz : coordinates (fun i=>v (A i)) l=(fun _=>0) := by
    funext g
    let t := fun i=>l0 j i*v (A0 j i) g
    change finSum (fun i=>t (Fin.cast eq.symm i))=0
    exact (cast_fin_sum eq.symm t).trans (congrFun (lz0 j) g)
  have aff (c : Fin (a+1)→R) (cm : finSum c=0)
      (cv : coordinates (fun i=>v (A i)) c=(fun _=>0)) : ∀ i,c i=0 := by
    let b := fun i=>c (Fin.cast eq i)
    have b0 : finSum b=0 := (cast_fin_sum eq c).trans cm
    have v0 : coordinates (fun i=>v (A0 j i)) b=(fun _=>0) := by
      funext t
      have e : (fun i=>b i*v (A0 j i) t)=(fun i=>c (Fin.cast eq i)*v (A (Fin.cast eq i)) t) := by
        funext i
        simp only [b,A,J,Fin.cast_cast,Fin.cast_refl,id]
      change finSum _=0
      rw [e]
      exact (cast_fin_sum eq (fun i=>c i*v (A i) t)).trans (congrFun cv t)
    intro i
    have res := aff0 j b b0 v0 (J i)
    simpa only [b,J,Fin.cast_cast,Fin.cast_refl,id] using res
  have EI : CoordinateIndependent (fun i : Fin a=>v (A i.succ)) := by
    have e : (C₀.singularBlocks.get j).count-1=a := by rw [Cj]
    have E : (fun i : Fin a=>v (A0 j (Fin.cast e.symm i).succ))=(fun i=>v (A i.succ)) := by
      funext i
      change v (A0 j (Fin.cast e.symm i).succ)=v (A0 j (J i.succ))
      congr 2
    rw [←E]
    exact independent_rows_cast e.symm _ (ei0 j)
  let F := fun i : Fin f=>FF.get (Fin.cast fl.symm i)
  let vf := fun i j=>v (F i) j/ω (F i)
  have fm i : F i∈centroidBlocks C := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i k : F i≠A k := by
    intro E
    have P := fpos i
    rw [E,az] at P
    grind only
  have df k i : D k≠F i := by
    intro e
    have P := fpos i
    rw [←e,dz] at P
    grind only
  have fj : Function.Injective F := by
    intro a b E
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  have rank : countSites C.singularTails=n := by
    have z : countSites C.regularBlocks=0 := by simp [reg,countSites]
    have p := C.split_cardinalities.1
    have q := C.kept_summary.1
    omega
  have lim (D : CentroidBlock m) (dm : D∈centroidBlocks C) t :
      RealConverges (fun s=>w s D*centroidCodeScaled X T s D t) (v D t) := by
    have H := hv D dm t
    unfold centroidCodeScaled
    have E : (fun s=>w s D*(T s*D.center X s t))=(fun s=>w s D*T s*D.center X s t) := by funext s;grind only
    rwa [E]
  apply eventual_lower_via_subsequence (fun t=>orderedTangentEnergy φ (T t*T t) (X t))
  intro σ ss
  let LL := fun (Y : Nat→R) (a : R) (h : RealConverges Y a)=>limit_along_strict_steps Y a h σ ss
  have hT' : DivergesPositively (fun t=>T (σ t)) := by
    intro a
    obtain ⟨N,H⟩ := hT a
    exact ⟨N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨τ,_,lower⟩ := fourteenth_actual_single_simplex_low_height_subsequenceSevenResidual C full reg ho
    (fun t=>X (σ t)) (fun i j=>LL _ _ (hX i j)) (fun t=>T (σ t)) rank K hk0 (fun t=>ht _) hT' (fun t=>cap _)
    (fun t=>w (σ t)) ω v (fun t=>h0 _) (fun D dh=>LL _ _ (hw D dh)) (fun D dh j=>LL _ _ (lim D dh j))
    mass size A am aa az D dm di dz ad l lp lm lz aff EI dind ed doff F fm fj fd df vf
    (fun i j=>LL _ _ (finite _ (fm i) (fpos i) j)) φ φ0 φ1
  exact ⟨τ,by simpa only [target] using lower⟩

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
