import AWGNActualTwoOppositePairsNonzeroReceiver
import AWGNActualFourHeavyTwoPairLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm IndexedRank OriginData orthogBlocks countSites coordinates finSum gathered Walk codeGram)

set_option maxHeartbeats 1500000 in
theorem weighted_labelled_two_opposite_pairs_nonzero_lower {m n k : Nat}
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
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (relA : ∀ j,v (A 1) j= -(cA*v (A 0) j)) (relB : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (AB : dot (v (A 0)) (v (B 0))=0)
    (oppA : dot (v (A 1)) (v (A 0))<0) (oppB : dot (v (B 1)) (v (B 0))<0)
    (alive : ∃ D∈FF,∃ j,v D j≠0) :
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
  have fj a b (E : F a=F b) : a=b := by
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  let ret : CentroidBlock m→Fin (k+2) :=
    fun D=>if h : ∃ r,F r=D then (Classical.choose h).succ.succ
      else if ∃ i,B i=D then (0:Fin (k+1)).succ else 0
  have ra a : ret (A a)=0 := by
    have nf : ¬∃ r,F r=A a := by rintro ⟨r,E⟩;exact fd r a E
    have nb : ¬∃ r,B r=A a := by rintro ⟨r,E⟩;exact bd r a E
    simp only [ret,dite_eq_right nf,ite_eq_right nb]
  have rb b : ret (B b)=(0:Fin (k+1)).succ := by
    have nf : ¬∃ r,F r=B b := by rintro ⟨r,E⟩;exact fb r b E
    have yes : ∃ r,B r=B b := ⟨b,rfl⟩
    simp only [ret,dite_eq_right nf,ite_eq_left yes]
  have rf r : ret (F r)=r.succ.succ := by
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
  obtain ⟨D,hD,j,hvD⟩ := alive
  obtain ⟨i,ii⟩ := List.mem_iff_get.mp hD
  let q : Fin k := Fin.cast lens i
  have ji : F q=D := by
    change FF.get (Fin.cast lens.symm (Fin.cast lens i))=D
    simpa only [Fin.cast_cast,Fin.cast_refl,id] using ii
  have nz : f q j≠0 := by
    intro E
    have H := AwgnFieldToolkit.div_mul_cancel (a:=v (F q) j) (show ω (F q)≠0 by have P:=fpos q;grind only)
    change f q j*ω (F q)=v (F q) j at H
    rw [E,AwgnFieldToolkit.zero_mul,ji] at H
    exact hvD H.symm
  exact actual_two_opposite_pairs_nonzero_receiver_lower C hfull reg ho X hX T A B F bd fd fb fj am bm fm ret ra rb rf
    rank K hk0 ht hT cap w ω v f h0 hw lim mass az bz fpos oppA oppB cA cB ca cb relA relB AB
    ⟨q,j,nz⟩ (fun i=>finite _ (fm i) (fpos i)) φ φ0 φ1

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
