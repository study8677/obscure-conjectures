import GridCertAll1155
import ThirdCertAll1155
import RecoveredAllCutResiduals
import ModelNormalize1155

namespace Recovery1155
open N1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def GridWitness1155.key (W : GridWitness1155) : Residual := (W.d,W.e,W.i)
def ThirdWitness1155.key (W : ThirdWitness1155) : Residual := (W.d,W.e,W.i)
def GridWitness1155.matches (W : GridWitness1155) : Prop :=
  let l := (W.a.val,W.b.val)
  let r := (W.c.val,W.d'.val)
  let m := normalizedOther1155 W.d W.e W.i
  (l=(0,W.d) ∧ r=m) ∨ (l=m ∧ r=(0,W.d))
instance (W : GridWitness1155) : Decidable W.matches := by unfold GridWitness1155.matches;infer_instance
def ThirdWitness1155.matches (W : ThirdWitness1155) : Prop :=
  (W.a.val,W.b.val)=(0,W.d) ∧ (W.c.val,W.d'.val)=normalizedOther1155 W.d W.e W.i ∧ W.x≠W.y
instance (W : ThirdWitness1155) : Decidable W.matches := by unfold ThirdWitness1155.matches;infer_instance
def knownKeys1155 : List Residual :=
  (22,216,95)::(gridCases1155.map GridWitness1155.key++thirdCases1155.map ThirdWitness1155.key)
def keyNumber1155 (r : Residual) : Nat := r.1*1000000+r.2.1*1000+r.2.2
theorem keys_bind1155 :
    allResiduals.all (fun k=>decide (k∈knownKeys1155))=true := by decide +kernel
theorem grid_links_valid1155 : gridCases1155.all (fun W=>decide W.matches)=true := by decide +kernel
theorem third_links_valid1155 : thirdCases1155.all (fun W=>decide W.matches)=true := by decide +kernel
theorem seed_links_valid1155 : normalizedOther1155 22 216 95=(214,1153) := by decide +kernel
theorem key_has_certificate1155 (r : Residual) (rm : r∈allResiduals) :
    r=(22,216,95) ∨ (∃ W:GridWitness1155, W.key=r∧W.matches∧W.ok=true) ∨
      (∃ W:ThirdWitness1155,W.key=r∧W.matches∧W.box.hi<0) := by
  have km := _root_.of_decide_eq_true (List.all_eq_true.mp keys_bind1155 r rm)
  simp only [knownKeys1155,List.mem_cons,List.mem_append] at km
  rcases km with h|h|h
  · exact Or.inl h
  · obtain ⟨W,Wm,Wk⟩ := List.mem_map.mp h
    exact Or.inr (Or.inl ⟨W,Wk,_root_.of_decide_eq_true (List.all_eq_true.mp grid_links_valid1155 W Wm),
      List.all_eq_true.mp gridCases1155_pass W Wm⟩)
  · obtain ⟨W,Wm,Wk⟩ := List.mem_map.mp h
    exact Or.inr (Or.inr ⟨W,Wk,_root_.of_decide_eq_true (List.all_eq_true.mp third_links_valid1155 W Wm),
      _root_.of_decide_eq_true (List.all_eq_true.mp thirdCases1155_pass W Wm)⟩)

#print axioms key_has_certificate1155
end Recovery1155
