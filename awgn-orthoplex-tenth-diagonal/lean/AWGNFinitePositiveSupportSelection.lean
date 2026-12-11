import AWGNPhysicalRankKEnergy
import AWGNTenthLowHeightInventory

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

theorem fold_rank_filter_zero {α : Type} (g : α→R) (p : α→Bool) (L : List α)
    (hz : ∀ i,p i=false→g i=0) :
    ((L.filter p).map g).foldr (·+·) 0=(L.map g).foldr (·+·) 0 := by
  induction L with
  | nil=>rfl
  | cons a L ih=>
    cases ha : p a
    · simp only [List.filter_cons,ha,Bool.false_eq_true,ite_false,List.map_cons,List.foldr_cons,ih,hz a ha,AwgnFieldToolkit.zero_add]
    · simp only [List.filter_cons,ha,ite_true,List.map_cons,List.foldr_cons,ih]

set_option maxHeartbeats 5200000 in
theorem finite_positive_support_selection {b d : Nat} (D : Fin b→Fin d→R) (c : Fin b→R)
    (c0 : ∀ i,0≤c i) (act : ∃ i,0<c i) :
    ∃ a : Nat,0<a ∧ ∃ pick : Fin a→Fin b,Function.Injective pick ∧
      (∀ i,0<c (pick i)) ∧ (∀ i,0<c i→∃ j,pick j=i) ∧
      coordinates D c=coordinates (fun i=>D (pick i)) (fun i=>c (pick i)) := by
  classical
  let L := List.ofFn (fun i : Fin b=>i)
  let p := fun i=>decide (0<c i)
  let S := L.filter p
  have LN : L.Nodup := AwgnFieldProjection.nodup_ofFn_injective _ (fun _ _ e=>e)
  have SN : S.Nodup := LN.filter _
  let pick := fun i : Fin S.length=>S.get i
  have pi : Function.Injective pick := fun i j h=>nodup_list_get_inj SN i j h
  have pos i : 0<c (pick i) := by
    have H := S.get_mem i
    have e := (List.mem_filter.mp H).2
    exact of_decide_eq_true e
  have yes i (h : 0<c i) : ∃ j,pick j=i := by
    have H : i∈S := List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true h⟩
    exact List.mem_iff_get.mp H
  obtain ⟨i,hi⟩ := act
  obtain ⟨j,_⟩ := yes i hi
  refine ⟨S.length,by have H:=j.isLt;omega,pick,pi,pos,yes,?_⟩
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
