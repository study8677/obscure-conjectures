import AWGNFinitePositiveSupportSelection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)

theorem filter_lengths_partition {α : Type} (p : α→Bool) (L : List α) :
    (L.filter p).length+(L.filter (fun i=>!(p i))).length=L.length := by
  induction L with
  | nil=>rfl
  | cons a L ih=>
    cases h : p a <;> simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,Bool.not_false,Bool.not_true,ite_true,List.length_cons]
    all_goals omega

set_option maxHeartbeats 8300000 in
theorem finite_guard_support_partition {b d : Nat} (D : Fin b→Fin d→R) (c : Fin b→R)
    (c0 : ∀ i,0≤c i) (act : ∃ i,0<c i) :
    ∃ a k : Nat, a+k=b ∧ 0<a ∧
      ∃ take : Fin a→Fin b,∃ stay : Fin k→Fin b,
      Function.Injective take ∧ Function.Injective stay ∧
      (∀ i,0<c (take i)) ∧ (∀ i,c (stay i)=0) ∧ (∀ i j,take i≠stay j) ∧
      coordinates D c=coordinates (fun i=>D (take i)) (fun i=>c (take i)) := by
  classical
  let L := List.ofFn (fun i : Fin b=>i)
  let p := fun i=>decide (0<c i)
  let S := L.filter p
  let T := L.filter (fun i=>!(p i))
  have LN : L.Nodup := AwgnFieldProjection.nodup_ofFn_injective _ (fun _ _ e=>e)
  have SN : S.Nodup := LN.filter _
  have TN : T.Nodup := LN.filter _
  let pick := fun i : Fin S.length=>S.get i
  let keep := fun i : Fin T.length=>T.get i
  have pi : Function.Injective pick := fun i j h=>nodup_list_get_inj SN i j h
  have ki : Function.Injective keep := fun i j h=>nodup_list_get_inj TN i j h
  have pos i : 0<c (pick i) := by
    have H := S.get_mem i
    have e := (List.mem_filter.mp H).2
    exact of_decide_eq_true e
  have zer i : c (keep i)=0 := by
    have H := T.get_mem i
    have e := (List.mem_filter.mp H).2
    have H0 : p (keep i)=false := by
      change !(p (keep i))=true at e
      cases h : p (keep i)
      · rfl
      · rw [h] at e
        exact False.elim (Bool.noConfusion e)
    have no : ¬0<c (keep i) := fun h=>by
      have T := decide_eq_true h
      change decide (0<c (keep i))=false at H0
      rw [H0] at T;cases T
    have H1 := c0 (keep i)
    grind only
  have yes i (h : 0<c i) : ∃ j,pick j=i := by
    have H : i∈S := List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true h⟩
    exact List.mem_iff_get.mp H
  obtain ⟨i,hi⟩ := act
  obtain ⟨j,_⟩ := yes i hi
  have eqSize : S.length+T.length=b := by
    simpa only [S,T,L,List.length_ofFn] using filter_lengths_partition p L
  refine ⟨S.length,T.length,eqSize,by have H:=j.isLt;omega,pick,keep,pi,ki,pos,zer,?_,?_⟩
  · intro i j h
    have p := pos i
    rw [h,zer j] at p
    grind only
  funext j
  let g := fun i=>c i*D i j
  have hz i (h : p i=false) : g i=0 := by
    have e : ¬0<c i := fun k=>by have T:=decide_eq_true k;change decide (0<c i)=false at h;rw [h] at T;cases T
    have H := c0 i
    have q : c i=0 := by grind only
    dsimp [g];rw [q,AwgnFieldToolkit.zero_mul]
  change finSum g=finSum (fun i=>g (S.get i))
  rw [fin_sum_on_list]
  have B := fold_rank_filter_zero g p L hz
  rw [B]
  unfold L finSum
  rw [List.map_ofFn]
  rfl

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
