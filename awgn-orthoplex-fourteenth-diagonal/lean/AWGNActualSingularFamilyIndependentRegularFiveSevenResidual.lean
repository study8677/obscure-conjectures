import AWGNActualSingularFamilyIndependentRegular
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent codeGram Walk OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks countSites gathered)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)


set_option maxHeartbeats 4700000 in
theorem actual_singular_family_local_tails_with_regular_fiveSevenResidual {m d h b : Nat}
    (base H : List (CentroidBlock m)) (Hn : H.Nodup) (HS : H⊆base) (hlen : H.length=h)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (hz : ∀ B∈H,ω B=0) (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (y : Fin h→Fin 7→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (H.get (Fin.cast hlen.symm i))) (v (H.get (Fin.cast hlen.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L0 : List (VectorBlock R 7)} {O0 : OriginData (fun i j=>y i j/u i) L0}
    (C0 : IndexedRank (fun i j=>y i j/u i) O0)
    (OC : O0.flatten.Perm (List.finRange h)) (conn : ∀ D∈L0,ConnectedUnitBlock D)
    (OO : L0.Pairwise orthogBlocks) (reg : countSites C0.regularBlocks=b) :
    let S := C0.singularBlocks
    let a := fun i : Fin S.length=>(S.get i).count-1
    ∃ D : Fin b→CentroidBlock m,(∀ k,D k∈base) ∧ (∀ k,ω (D k)=0) ∧ ∃ A : (i : Fin S.length)→Fin (a i+1)→CentroidBlock m,
      (∀ i j,A i j∈base) ∧ (∀ i j,ω (A i j)=0) ∧
      (∀ k i j,D k≠A i j) ∧ (∀ i j k,dot (v (A i j)) (v (D k))=0) ∧
      (∀ i j,i≠j→∀ a b,A i a≠A j b) ∧
      (∀ i,Function.Injective (A i)) ∧
      (∀ i j,i≠j→∀ a b,dot (v (A i a)) (v (A j b))=0) ∧
      ∃ l : (i : Fin S.length)→Fin (a i+1)→R,
        (∀ i j,0<l i j) ∧ (∀ i,finSum (l i)=1) ∧
        (∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0)) ∧
        (∀ i (c : Fin (a i+1)→R),finSum c=0→coordinates (fun j=>v (A i j)) c=(fun _=>0)→∀ j,c j=0) ∧
        (∀ i,CoordinateIndependent (fun j : Fin (a i)=>v (A i j.succ))) ∧
        Function.Injective D ∧ CoordinateIndependent (fun k=>v (D k)) ∧
        (∀ i j, i≠j→dot (v (D i)) (v (D j))≤0) := by
  classical
  intro S a
  obtain ⟨q,ix,ixE,ixi,ixdis,dep,bc,orth,qd,qp,qi,qind⟩ := singular_origins_labelled_with_independent_regular C0 OC OO conn reg
  let Y := fun i j=>y i j/u i
  let idx := fun i : Fin h=>H.get (Fin.cast hlen.symm i)
  have eq i : a i+1=(S.get i).count := by
    have P : 0<(S.get i).count := (bc i).nonempty
    change (S.get i).count-1+1=(S.get i).count
    exact Nat.sub_add_cancel P
  let p := fun i (j : Fin (a i+1))=>ix i (Fin.cast (eq i) j)
  let A := fun i j=>idx (p i j)
  have fe i j : Y (p i j)=(S.get i).vector (Fin.cast (eq i) j) := ixE _ _
  have inj i j k (E : A i j=A i k) : j=k := by
    have a := nodup_list_get_inj Hn _ _ E
    have b : p i j=p i k := Fin.ext (congrArg (fun j : Fin H.length=>j.val) a)
    have c := ixi i _ _ b
    exact Fin.ext (congrArg (fun j : Fin (S.get i).count=>j.val) c)
  have dis i j (ne : i≠j) a b : A i a≠A j b := by
    intro E
    have K := nodup_list_get_inj Hn _ _ E
    exact ixdis _ _ ne _ _ (Fin.ext (congrArg (fun j : Fin H.length=>j.val) K))
  have mm i j : A i j∈H := H.get_mem _
  have az i j : ω (A i j)=0 := hz _ (mm i j)
  have sc i : (fun j=>u i*Y i j)=y i := by
    funext j
    have E := div_mul_cancel (a:=y i j) (show u i≠0 by have H:=up i;grind only)
    dsimp [Y]
    grind only
  have G i j : dot (v (idx i)) (v (idx j))=(u i*u j)*dot (Y i) (Y j) := by
    change dot (v (idx i)) (v (idx j))=(u i*u j)*dot (Y i) (Y j)
    rw [gram,←sc i,←sc j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have pOrth i j (ne : i≠j) a b : dot (v (A i a)) (v (A j b))=0 := by
    change dot (v (idx (p i a))) (v (idx (p j b)))=0
    rw [G,orth i j ne,AwgnFieldToolkit.mul_zero]
  have component i :
      ∃ l : Fin (a i+1)→R,(∀ j,0<l j) ∧ finSum l=1 ∧ coordinates (fun j=>v (A i j)) l=(fun _=>0) ∧
        (∀ c : Fin (a i+1)→R,finSum c=0→coordinates (fun j=>v (A i j)) c=(fun _=>0)→∀ j,c j=0) ∧
        CoordinateIndependent (fun j : Fin (a i)=>v (A i j.succ)) := by
    let Y' := fun j=>Y (p i j)
    let X' := fun j=>v (A i j)
    have Yd : ¬CoordinateIndependent Y' := by
      intro h
      apply dep i i.isLt
      have E : (fun j=>Y' (Fin.cast (eq i).symm j))=(S.get i).vector := by
        funext j
        simp only [Y',fe,Fin.cast_cast,Fin.cast_refl,id]
      rw [←E]
      exact independent_rows_cast (eq i).symm _ h
    have Yc j k : Walk (codeGram Y') j k := by
      have walk {j k : Fin (S.get i).count} (p : Walk (codeGram (S.get i).vector) j k) :
          Walk (codeGram Y') (Fin.cast (eq i).symm j) (Fin.cast (eq i).symm k) := by
        induction p with
        | zero => exact Walk.zero
        | @step b c w ne lt ih =>
          apply Walk.step ih
          · intro H;exact ne (Fin.ext (congrArg (fun j : Fin (a i+1)=>j.val) H))
          · change dot (Y' (Fin.cast (eq i).symm b)) (Y' (Fin.cast (eq i).symm c))<0
            simpa only [Y',fe,Fin.cast_cast,Fin.cast_refl,id,codeGram] using lt
      have H := walk ((bc i).conn (Fin.cast (eq i) j) (Fin.cast (eq i) k))
      simpa only [Fin.cast_cast,Fin.cast_refl,id] using H
    obtain ⟨xc,xd⟩ := connected_dependency_scaled_gram_transfer X' Y' (fun j=>u (p i j)) (fun j=>up _)
      (fun j k=>G _ _) Yc Yd
    have pos j : 0<dot (X' j) (X' j) := by
      apply centroid_heavy_self_positive
      have M := mass _ (HS (mm i j))
      rwa [az i j,AwgnFieldToolkit.zero_add] at M
    have off j k (ne : j≠k) : dot (X' j) (X' k)≤0 := by
      change dot (v (idx (p i j))) (v (idx (p i k)))≤0
      rw [G]
      have hp : p i j≠p i k := fun E=>ne (inj i j k (congrArg idx E))
      have M := mul_nonneg (le_of_lt (mul_pos (up (p i j)) (up (p i k))))
        (show 0≤ -(dot (Y (p i j)) (Y (p i k))) by have P:=nonac _ _ hp;grind only)
      grind only
    exact connected_nonacute_dependent_simplex X' pos off xc xd
  let l := fun i=>Classical.choose (component i)
  have spec i := Classical.choose_spec (component i)
  let D := fun k=>idx (q k)
  have qH k : D k∈H := H.get_mem _
  have qne k i j : D k≠A i j := by
    intro e
    have JE := nodup_list_get_inj Hn _ _ e
    exact qd k i (Fin.cast (eq i) j) (Fin.ext (congrArg (fun i : Fin H.length=>i.val) JE))
  have qor i j k : dot (v (A i j)) (v (D k))=0 := by
    change dot (v (idx (p i j))) (v (idx (q k)))=0
    rw [G,qp,AwgnFieldToolkit.mul_zero]
  have Dinj : Function.Injective D := by
    intro i j e
    have JE := nodup_list_get_inj Hn _ _ e
    exact qi (Fin.ext (congrArg (fun i : Fin H.length=>i.val) JE))
  have DI : CoordinateIndependent (fun k=>v (D k)) :=
    independent_scaled_gram_pullback (fun k=>v (D k)) (fun k=>Y (q k)) (fun k=>u (q k))
      (fun k=>up _) (fun i j=>G _ _) qind
  have Doff i j (ne : i≠j) : dot (v (D i)) (v (D j))≤0 := by
    change dot (v (idx (q i))) (v (idx (q j)))≤0
    rw [G]
    have P := nonac (q i) (q j) (fun e=>ne (qi e))
    have H := mul_nonneg (le_of_lt (mul_pos (up (q i)) (up (q j))))
      (show 0≤ -(dot (Y (q i)) (Y (q j))) by grind only)
    grind only
  exact ⟨D,fun k=>HS (qH k),fun k=>hz _ (qH k),A,fun i j=>HS (mm i j),az,qne,qor,dis,
    (fun i {_ _} h=>inj i _ _ h),pOrth,l,
    fun i=>(spec i).1,fun i=>(spec i).2.1,fun i=>(spec i).2.2.1,fun i=>(spec i).2.2.2.1,
    (fun i=>(spec i).2.2.2.2),Dinj,DI,Doff⟩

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
