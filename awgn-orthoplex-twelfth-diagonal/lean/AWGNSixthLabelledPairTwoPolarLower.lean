import AWGNActualPairTwoPolarLower
import AWGNSixthDisconnectedThreeLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm IndexedRank OriginData orthogBlocks countSites coordinates finSum gathered Walk codeGram)

set_option maxHeartbeats 1500000 in
theorem weighted_sixth_labelled_pair_two_polar_lower {m n k : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+3)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges
      (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (A B : Fin 2→CentroidBlock m) (FF : List (CentroidBlock m)) (Fn : FF.Nodup)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ B∈FF,0<ω B)
    (lens : FF.length=k) (srcInj : ∀ i j,fourSource A B i=fourSource A B j→i=j)
    (c : R) (cp : 0<c) (rel : ∀ j,v (A 1) j= -(c*v (A 0) j))
    (ab : ∀ i,dot (v (A 0)) (v (B i))=0)
    (det : 0<dot (v (B 0)) (v (B 0))*dot (v (B 1)) (v (B 1))-
      dot (v (B 0)) (v (B 1))*dot (v (B 0)) (v (B 1))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  let F := fun i : Fin k=>FF.get (Fin.cast lens.symm i)
  let f := fun i j=>v (F i) j/ω (F i)
  have fm i : F i∈centroidBlocks C := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i j : F i≠A j := by
    intro X
    have Q:=fpos i
    rw [X,az] at Q
    grind only
  have fb i j : F i≠B j := by
    intro X
    have Q:=fpos i
    rw [X,bz] at Q
    grind only
  have bd i j : B i≠A j := by
    intro E
    have J : fourSource A B (Fin.natAdd 2 i)=fourSource A B (Fin.castAdd 2 j) := by
      rwa [fourSource_right,fourSource_left]
    have H := congrArg (fun i : Fin 4=>i.val) (srcInj _ _ J)
    change 2+i.val=j.val at H
    omega
  have b01 : B 0≠B 1 := by
    intro E
    have J : fourSource A B (Fin.natAdd 2 (0:Fin 2))=fourSource A B (Fin.natAdd 2 (1:Fin 2)) := by
      rwa [fourSource_right,fourSource_right]
    have H := srcInj _ _ J
    exact (by decide : Fin.natAdd 2 (0:Fin 2)≠Fin.natAdd 2 (1:Fin 2)) H
  have fj a b (E : F a=F b) : a=b := by
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  let ret := fun D=>if h : ∃ r,F r=D then (Classical.choose h).succ else 0
  have r0 (D : CentroidBlock m) (h : ∀ j,F j≠D) : ret D=0 := by
    have nf : ¬∃ r,F r=D := by rintro ⟨r,E⟩;exact h r E
    simp only [ret,dite_eq_right nf]
  have ra i : ret (fourSource A B i)=0 := Fin.addCases (m:=2) (n:=2)
    (fun i=>by rw [fourSource_left];exact r0 _ (fun j=>fd j i))
    (fun i=>by rw [fourSource_right];exact r0 _ (fun j=>fb j i)) i
  have rf r : ret (F r)=r.succ := by
    have yes : ∃ a,F a=F r := ⟨r,rfl⟩
    simp only [ret,dite_eq_left yes,Fin.succ_inj]
    exact fj _ _ (Classical.choose_spec yes)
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
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
  have p0 : 0<dot (v (A 0)) (v (A 0)) := by
    apply centroid_heavy_self_positive
    have E := mass _ (am 0)
    rwa [az,AwgnFieldToolkit.zero_add] at E
  have E : v (A 1)=(fun j=>(-c)*v (A 0) j) := by funext j;rw [rel];grind only
  have opp : dot (v (A 1)) (v (A 0))<0 := by
    rw [E,dot_scale_left_real]
    have P := AwgnFieldToolkit.mul_pos cp p0
    grind only
  have af i : dot (v (A 0)) (f i)=0 := by
    have U : (fun j=>ω (F i)*f i j)=v (F i) := by
      funext j
      have H := AwgnFieldToolkit.div_mul_cancel (a:=v (F i) j) (show ω (F i)≠0 by have PP:=fpos i;grind only)
      dsimp [f]
      grind only
    have H := px _ (am 0) _ (fm i) (Ne.symm (fd i 0)) (az 0)
    have J := px _ (am 1) _ (fm i) (Ne.symm (fd i 1)) (az 1)
    rw [←U,dot_scale_right_real] at H J
    rw [E,dot_scale_left_real] at J
    have H0 := fpos i
    by_cases Z : dot (v (A 0)) (f i)=0
    · exact Z
    · by_cases G : 0<dot (v (A 0)) (f i)
      · have G' := AwgnFieldToolkit.mul_pos H0 G
        grind only
      · have G' := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos H0 cp)
          (show 0< -(dot (v (A 0)) (f i)) by grind only)
        grind only
  exact actual_pair_two_polar_lower C hfull reg ho X hX T A B F bd fd fb srcInj am bm fm ret ra rf
    rank K hk0 ht hT cap w ω v f h0 hw lim mass az bz fpos opp c cp rel ab af
    (px _ (bm 0) _ (bm 1) b01 (bz 0)) det (fun i=>finite _ (fm i) (fpos i)) φ φ0 φ1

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
