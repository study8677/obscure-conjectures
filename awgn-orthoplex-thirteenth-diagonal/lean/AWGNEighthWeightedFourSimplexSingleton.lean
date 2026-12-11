import AWGNEighthActualFourSimplexSingleton
import AWGNSimplexSingletonLabelCoverage
import AWGNActualFourHeavyTwoPairLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm IndexedRank OriginData orthogBlocks countSites coordinates finSum gathered Walk codeGram)

set_option maxHeartbeats 1500000 in
theorem eighth_weighted_labelled_four_simplex_singleton_lower {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+4)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges
      (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (A : Fin 4→CentroidBlock m) (B : CentroidBlock m) (FF : List (CentroidBlock m)) (Fn : FF.Nodup)
    (am : ∀ i,A i∈centroidBlocks C) (bm : B∈centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (az : ∀ i,ω (A i)=0) (bz : ω B=0) (fp : ∀ B∈FF,0<ω B)
    (lens : FF.length=k) (srcInj : ∀ i j,(Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)) i=(Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)) j→i=j)
    (l : Fin 4→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (aff : ∀ c : Fin 4→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0)
    (tind : AwgnFieldProjection.CoordinateIndependent (fun i : Fin 3=>v (A i.succ)))
    (AB : ∀ i,dot (v (A i)) (v B)=0)
    (fullLen : (centroidBlocks C).length=5+k) :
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
  have fb i : F i≠B := by
    intro X
    have H:=fpos i
    rw [X,bz] at H
    grind only
  have bd j : B≠A j := by
    intro E
    have J : (Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)) (Fin.natAdd 4 (0:Fin 1))=
        (Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)) (Fin.castAdd 1 j) := by
      rwa [Fin.addCases_left,Fin.addCases_right]
    have H := congrArg (fun i : Fin 5=>i.val) (srcInj _ _ J)
    change 4=j.val at H
    have I := j.isLt
    omega
  have fj a b (E : F a=F b) : a=b := by
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  let ret : CentroidBlock m→Fin (k+1) :=
    fun D=>if h : ∃ r,F r=D then (Classical.choose h).succ else 0
  have ra a : ret (A a)=0 := by
    have nf : ¬∃ r,F r=A a := by rintro ⟨r,E⟩;exact fd r a E
    simp only [ret,dite_eq_right nf]
  have rb : ret B=0 := by
    have nf : ¬∃ r,F r=B := by rintro ⟨r,E⟩;exact fb r E
    simp only [ret,dite_eq_right nf]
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
  have cov := simplex_singleton_and_finite_have_coverage (centroidBlocks C) ω A B FF Fn am bm FS az bz fp lens srcInj fullLen
  exact eighth_actual_four_simplex_singleton_lower C hfull reg ho X hX T A B F bd fd fb am bm fm ret ra rb rf
    rank K hk0 ht hT cap w ω v f h0 hw lim mass az bz fpos l lp lm lz aff tind AB cov
    (fun i=>finite _ (fm i) (fpos i)) φ φ0 φ1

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
