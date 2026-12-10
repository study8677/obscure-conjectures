import AWGNWeightedFourActualClosure
import AWGNWeightedFourLimitShape
import AWGNGeneralFourRayDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites)

def WeightedDegenerateThreeResidual {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
  ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧
    F⊆base ∧ (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧ H.length+F.length=k+2 ∧ H.length=3 ∧
      ∃ B∈H, ∃ D∈H, B≠D ∧ ∃ p q:R,0<p ∧ 0<q ∧ ∀ l,p*v B l+q*v D l=0

set_option maxHeartbeats 1800000 in
theorem weighted_four_or_degenerate_three_dispatch {m n k : Nat}
    {V : Fin m→Fin (n+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (hRank : C.singularCount=k+2)
    (X : Nat→Fin m→Fin (n+2)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+2)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges
      (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (res : WeightedDegenerateThreeFourResidual (centroidBlocks C) k ω v) :
    (∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t)) ∨
      WeightedDegenerateThreeResidual (centroidBlocks C) k ω v := by
  classical
  obtain ⟨HH,FF,Hn,Fn,HS,FS,hz,fp,lens,four|three⟩ := res
  · left
    let Z : Fin 4→CentroidBlock m := fun i=>HH.get (Fin.cast four.symm i)
    have zm i : Z i∈HH := HH.get_mem _
    have zi (i j : Fin 4) (h : Z i=Z j) : i=j := by
      have e := nodup_list_get_inj Hn _ _ h
      exact Fin.ext (congrArg (fun i : Fin HH.length=>i.val) e)
    have z0 i : ω (Z i)=0 := hz _ (zm i)
    have mz i : coordSize (v (Z i))=1 := by
      have h := mass (Z i) (HS (zm i))
      rwa [z0,AwgnFieldToolkit.zero_add] at h
    have sites := singular_only_centroid_sites_nodup C reg hfull
    have normals := all_singular_normalized_centroid_profile_is_normal C hfull reg sites
      X hX T hT ht K cap w ω h0 hw v hv
    have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
    obtain ⟨i,j,l,ij,il,jl,oppA,oppB,ort,_⟩ := weighted_four_profiles_shape C ho hKept (fun i=>v (Z i))
      (fun i=>normals (Z i) (HS (zm i))) (fun i=>centroid_heavy_self_positive _ (mz i))
      (fun i j ij=>px (Z i) (HS (zm i)) (Z j) (HS (zm j)) (fun E=>ij (zi i j E)) (z0 i))
    let P := headFourLabelOrder i j l
    let Q := headFourLabelInverse i j l
    obtain ⟨inv,rinv⟩ := head_four_label_order_inverse i j l ij il jl
    let A := fun a : Fin 2=>Z (P (Fin.castAdd 2 a))
    let B := fun b : Fin 2=>Z (P (Fin.natAdd 2 b))
    have am a : A a∈centroidBlocks C := HS (zm _)
    have bm b : B b∈centroidBlocks C := HS (zm _)
    have ab a b : A a≠B b := by
      intro E
      have H := congrArg Q (zi _ _ E)
      change Q (P (Fin.castAdd 2 a))=Q (P (Fin.natAdd 2 b)) at H
      simp only [P,Q,inv] at H
      have I := congrArg (fun x : Fin 4=>x.val) H
      have h := a.isLt
      simp only [Fin.val_castAdd,Fin.val_natAdd] at I
      omega
    have Flen : FF.length=k-2 := by omega
    let F := fun a : Fin (k-2)=>FF.get (Fin.cast Flen.symm a)
    have ff a : F a∈FF := FF.get_mem _
    have fm a : F a∈centroidBlocks C := FS (ff a)
    have fa a : 0<ω (F a) := fp _ (ff a)
    have af a r : A a≠F r := by
      intro E
      have H := z0 (P (Fin.castAdd 2 a))
      change ω (A a)=0 at H
      rw [E] at H
      have I := fa r
      grind only
    have bf a r : B a≠F r := by
      intro E
      have H := z0 (P (Fin.natAdd 2 a))
      change ω (B a)=0 at H
      rw [E] at H
      have I := fa r
      grind only
    have HFn : (HH++FF).Nodup := by
      apply List.pairwise_append.mpr
      exact ⟨Hn,Fn,fun a ha b hb e=>by
        have Q := hz a ha
        have P := fp b hb
        rw [e] at Q
        grind only⟩
    have HFsub : HH++FF⊆centroidBlocks C := by
      intro Z h
      rcases List.mem_append.mp h with h|h
      · exact HS h
      · exact FS h
    have HFlen : (HH++FF).length=(centroidBlocks C).length := by
      rw [List.length_append,centroid_blocks_count,hRank,lens]
    have cov D (dm : D∈centroidBlocks C) (da : ∀ a,D≠A a) (db : ∀ b,D≠B b) : ∃ r,F r=D := by
      have H := equal_length_nodup_subset_cover _ _ HFn HFsub HFlen dm
      rcases List.mem_append.mp H with h|h
      · obtain ⟨t,ht⟩ := List.get_of_mem h
        have e : Z (Fin.cast four t)=D := ht
        have hh : Z (P (Q (Fin.cast four t)))=D := by simpa only [P,Q,rinv] using e
        have nn : ∀ q : Fin (2+2),Z (P q)=D→False := by
          apply Fin.addCases
          · intro a I;exact da a I.symm
          · intro b I;exact db b I.symm
        exact False.elim (nn _ hh)
      · obtain ⟨t,ht⟩ := List.get_of_mem h
        exact ⟨Fin.cast Flen t,ht⟩
    have fj a b (E : F a=F b) : a=b := by
      have h := nodup_list_get_inj Fn _ _ E
      exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
    let ret := fun D=>if h : ∃ r,F r=D then (Classical.choose h).succ.succ else
       if ∃ b,B b=D then (0:Fin ((k-2)+1)).succ else 0
    have ra a : ret (A a)=0 := by
      have nf : ¬∃ r,F r=A a := by rintro ⟨r,h⟩;exact af a r h.symm
      have nb : ¬∃ b,B b=A a := by rintro ⟨b,h⟩;exact ab a b h.symm
      simp only [ret,dite_eq_right nf,ite_eq_right nb]
    have rb b : ret (B b)=(0:Fin ((k-2)+1)).succ := by
      have nf : ¬∃ r,F r=B b := by rintro ⟨r,h⟩;exact bf b r h.symm
      simp only [ret,dite_eq_right nf,ite_eq_left (show ∃ a,B a=B b from ⟨b,rfl⟩)]
    have rf r : ret (F r)=r.succ.succ := by
      have yes : ∃ a,F a=F r := ⟨r,rfl⟩
      simp only [ret,dite_eq_left yes,Fin.succ_inj]
      exact fj _ _ (Classical.choose_spec yes)
    have rank : countSites C.singularTails=n := by
      have z : countSites C.regularBlocks=0 := by simp [reg,countSites]
      have p := C.split_cardinalities.1
      have q := C.kept_summary.1
      omega
    have ha0 : A 0=Z 0 := by rfl
    have ha1 : A 1=Z i.succ := by rfl
    have hb0 : B 0=Z j.succ := by rfl
    have hb1 : B 1=Z l.succ := by rfl
    have lim (D : CentroidBlock m) (dm : D∈centroidBlocks C) t :
        RealConverges (fun s=>w s D*centroidCodeScaled X T s D t) (v D t) := by
      have H := hv D dm t
      unfold centroidCodeScaled
      have E : (fun s=>w s D*(T s*D.center X s t))=(fun s=>w s D*T s*D.center X s t) := by funext s;grind only
      rwa [E]
    have kEq : (k-2)+2=k := by omega
    intro ε he
    have low := all_singular_four_centroids_lower C hfull reg ho X hX T A B F ab af bf am bm fm ret ra rb rf cov rank K hk0 ht hT cap
      (fun t a=>w t (A a)) (fun t b=>w t (B b)) (fun t a=>h0 t (A a)) (fun t b=>h0 t (B b))
      (fun a=>by have h := hw (A a) (am a);change RealConverges _ (ω (Z (P (Fin.castAdd 2 a)))) at h;rwa [z0] at h)
      (fun b=>by have h := hw (B b) (bm b);change RealConverges _ (ω (Z (P (Fin.natAdd 2 b)))) at h;rwa [z0] at h)
      (fun a=>v (A a)) (fun b=>v (B b)) (fun r t=>v (F r) t/ω (F r))
      (fun a=>mz _) (fun b=>mz _)
      (by simpa only [ha0,ha1] using oppA) (by simpa only [hb0,hb1] using oppB)
      (by simpa only [ha0,hb0] using ort)
      (fun a=>lim (A a) (am a)) (fun b=>lim (B b) (bm b)) (fun r=>finite (F r) (fm r) (fa r))
      φ φ0 φ1 ε he
    rwa [kEq] at low
  · exact Or.inr ⟨HH,FF,Hn,Fn,HS,FS,hz,fp,lens,three⟩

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
