import TreeLayout

namespace WienerDiameter

def isum {α : Type} (L : List α) (f : α→Int) : Int := (L.map f).sum

theorem isum_cons {α : Type} (x : α) (L : List α) (f : α→Int) :
    isum (x::L) f=f x+isum L f := rfl

theorem isum_add {α : Type} (L : List α) (f g : α→Int) :
    isum L (fun v=>f v+g v)=isum L f+isum L g := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [isum_cons,ih]; omega

theorem isum_sub {α : Type} (L : List α) (f g : α→Int) :
    isum L (fun v=>f v-g v)=isum L f-isum L g := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [isum_cons,ih]; omega

theorem isum_mul {α : Type} (L : List α) (c : Int) (f : α→Int) :
    isum L (fun v=>c*f v)=c*isum L f := by
  induction L with
  | nil => simp [isum]
  | cons x L ih => simp only [isum_cons,ih,Int.mul_add]

theorem isum_le {α : Type} (L : List α) (f g : α→Int)
    (h : ∀ x∈L,f x≤g x) : isum L f≤isum L g := by
  induction L with
  | nil => exact Int.le_refl _
  | cons x L ih =>
    have A := h x (List.mem_cons_self ..)
    have B := ih (fun y hy=>h y (List.mem_cons.mpr (Or.inr hy)))
    simp only [isum_cons]
    omega

theorem isum_const {α : Type} (L : List α) (c : Int) :
    isum L (fun _=>c)=c*(L.length:Int) := by
  induction L with
  | nil => simp [isum]
  | cons x L ih => simp only [isum_cons,ih,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]; omega

theorem isum_swap {α β : Type} (L : List α) (R : List β) (f : α→β→Int) :
    isum L (fun x=>isum R (f x))=isum R (fun y=>isum L (fun x=>f x y)) := by
  induction L with
  | nil =>
    change 0=isum R (fun _=>0)
    rw [isum_const,Int.zero_mul]
  | cons x L ih =>
    simp only [isum_cons,ih]
    exact (isum_add R (f x) (fun y=>isum L (fun x=>f x y))).symm

theorem sumV_add (f g : V→Int) : sumV (fun v=>f v+g v)=sumV f+sumV g :=
  isum_add vertices f g
theorem sumV_sub (f g : V→Int) : sumV (fun v=>f v-g v)=sumV f-sumV g :=
  isum_sub vertices f g
theorem sumV_mul (c : Int) (f : V→Int) : sumV (fun v=>c*f v)=c*sumV f :=
  isum_mul vertices c f
theorem sumV_le (f g : V→Int) (h : ∀ x,f x≤g x) : sumV f≤sumV g :=
  isum_le vertices f g (fun x _=>h x)
theorem sumV_const (c : Int) : sumV (fun _=>c)=16*c := by
  have H := isum_const vertices c
  change sumV (fun _=>c)=c*(vertices.length:Int) at H
  rw [show vertices.length=16 by rfl,Int.mul_comm] at H
  exact H
theorem sumV_swap (f : V→V→Int) :
    sumV (fun x=>sumV (f x))=sumV (fun y=>sumV (fun x=>f x y)) :=
  isum_swap vertices vertices f

theorem nd_vertices : vertices.Nodup := by
  unfold vertices
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj e
  rw [List.getElem_ofFn,List.getElem_ofFn] at e
  exact congrArg Fin.val e

noncomputable def ind (p : Prop) : Int := @ite Int p (Classical.propDecidable p) 1 0
noncomputable def cnt (p : V→Prop) : Int := sumV (fun v=>ind (p v))

theorem ind_yes {p : Prop} (h : p) : ind p=1 := by unfold ind;rw [ite_eq_left h]
theorem ind_no {p : Prop} (h : ¬p) : ind p=0 := by unfold ind;rw [ite_eq_right h]
theorem ind_nonneg (p : Prop) : 0≤ind p := by
  classical
  by_cases h : p
  · simp [ind_yes h]
  · simp [ind_no h]

theorem ind_same (p q : Prop) (e : p↔q) : ind p=ind q := congrArg ind (propext e)

theorem ind_and (p q : Prop) : ind (p∧q)=ind p*ind q := by
  classical
  by_cases P : p <;> by_cases Q : q
  · simp [ind_yes P,ind_yes Q,ind_yes (show p∧q from ⟨P,Q⟩)]
  · simp [ind_yes P,ind_no Q,ind_no (fun h : p∧q=>Q h.2)]
  · simp [ind_no P,ind_yes Q,ind_no (fun h : p∧q=>P h.1)]
  · simp [ind_no P,ind_no Q,ind_no (fun h : p∧q=>P h.1)]

theorem cnt_nonneg (p : V→Prop) : 0≤cnt p := by
  have H := sumV_le (fun _=>0) (fun v=>ind (p v)) (fun v=>ind_nonneg _)
  rw [sumV_const] at H
  exact H

theorem ind_single (x : V) : cnt (fun y=>y=x)=1 := by
  classical
  have all (L : List V) : isum L (fun y=>ind (y=x))=((L.filter (fun y=>decide (y=x))).length:Int) := by
    induction L with
    | nil => rfl
    | cons y L ih =>
      rw [isum_cons,ih]
      by_cases e : y=x
      · simp [decide_eq_true e,ind_yes e]
        omega
      · simp [decide_eq_false e,ind_no e]
  change isum vertices (fun y=>ind (y=x))=1
  rw [all]
  let F := vertices.filter (fun y=>decide (y=x))
  have s₁ : F⊆[x] := by
    intro y hy
    have E := List.mem_filter.mp hy
    simpa using of_decide_eq_true E.2
  have s₂ : [x]⊆F := by
    intro y hy
    have E : y=x := by simpa using hy
    exact List.mem_filter.mpr ⟨in_vertices y,decide_eq_true E⟩
  have h₁ := (nd_vertices.sublist List.filter_sublist).length_le_of_subset s₁
  have h₂ := (show [x].Nodup by simp).length_le_of_subset s₂
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at h₁ h₂
  change (F.length:Int)=1
  change F.length≤1 at h₁
  change 1≤F.length at h₂
  omega

theorem cnt_prod (p q : V→Prop) :
    sumV (fun x=>sumV (fun y=>ind (p x)*ind (q y)))=cnt p*cnt q := by
  simp only [sumV_mul,cnt]
  have E : (fun x=>ind (p x)*sumV (fun v=>ind (q v)))=
      (fun x=>sumV (fun v=>ind (q v))*ind (p x)) := by funext x; rw [Int.mul_comm]
  rw [E,sumV_mul,Int.mul_comm]

end WienerDiameter
