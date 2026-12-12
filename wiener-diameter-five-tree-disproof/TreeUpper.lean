import TreeCounts

namespace WienerDiameter

def dsum (F : V→V→Int) : Int := sumV (fun x=>sumV (F x))
theorem dsum_le (F G : V→V→Int) (H : ∀ x y,F x y≤G x y) : dsum F≤dsum G :=
  sumV_le _ _ (fun x=>sumV_le _ _ (H x))
theorem dsum_add (F G : V→V→Int) : dsum (fun x y=>F x y+G x y)=dsum F+dsum G := by
  simp only [dsum,sumV_add]
theorem dsum_sub (F G : V→V→Int) : dsum (fun x y=>F x y-G x y)=dsum F-dsum G := by
  simp only [dsum,sumV_sub]
theorem dsum_mul (a : Int) (F : V→V→Int) : dsum (fun x y=>a*F x y)=a*dsum F := by
  simp only [dsum,sumV_mul]
theorem dsum_left (F : V→Int) : dsum (fun x _=>F x)=16*sumV F := by
  simp only [dsum,sumV_const,sumV_mul]
theorem dsum_right (F : V→Int) : dsum (fun _ y=>F y)=16*sumV F := by
  simp only [dsum,sumV_const]

namespace Layout
variable {A : Adj} {D : Metric}

def same (L : Layout A D) (x y : V) : Prop :=
  L.nonroot x ∧ L.nonroot y ∧ L.b x=L.b y

noncomputable def upper (L : Layout A D) (x y : V) : Int :=
  (L.h x:Int)+(L.h y:Int)+ind (L.side x≠L.side y)-2*ind (L.same x y)-
    2*ind (x=y∧L.isLeaf x)

theorem pair_upper (L : Layout A D) (S : Simple A) (E : Exact A D) (x y : V) :
    (D x y:Int)≤L.upper x y := by
  classical
  unfold upper
  by_cases eq : x=y
  · subst y
    have d : D x x=0 := (distance_zero A D E x x).mpr rfl
    rw [d]
    have U := L.depth_limit x
    have R : L.h x=0 ∨ L.h x=1 ∨ L.h x=2 := by omega
    rcases R with h|h|h <;> simp [same,nonroot,isLeaf,ind,h]
  · rw [ind_no (fun t : x=y∧L.isLeaf x=>eq t.1)]
    by_cases H : L.same x y
    · have small := L.short_route S E x y H.1 H.2.1 H.2.2
      have px : 0<L.h x := H.1
      have py : 0<L.h y := H.2.1
      have t : L.side x=L.side y := by rw [←L.branch_side x,H.2.2,L.branch_side y]
      rw [ind_yes H,ind_no (not_not_intro t)]
      omega
    · rw [ind_no H]
      have top := L.route S E x y
      by_cases q : L.side x=L.side y
      · rw [ite_eq_left q] at top
        rw [ind_no (not_not_intro q)]
        omega
      · rw [ite_eq_right q] at top
        rw [ind_yes q]
        omega

theorem cross_count (L : Layout A D) :
    dsum (fun x y=>ind (L.side x≠L.side y))=2*L.leftCount*L.rightCount := by
  have H : ∀ x y,ind (L.side x≠L.side y)=
      ind (L.side x=false)*ind (L.side y=true)+ind (L.side x=true)*ind (L.side y=false) := by
    intro x y
    cases a : L.side x <;> cases b : L.side y <;> simp [ind]
  rw [show (fun x y=>ind (L.side x≠L.side y))= _ from funext (fun x=>funext (H x)),
    dsum_add]
  unfold dsum
  rw [cnt_prod,cnt_prod]
  change L.leftCount*L.rightCount+L.rightCount*L.leftCount=_
  grind

theorem branch_pair (L : Layout A D) (x y : V) :
    sumV (fun a=>L.slot a x*L.slot a y)=ind (L.same x y) := by
  have E : (fun a=>L.slot a x*L.slot a y)=(fun a=>L.slot a y*L.slot a x) := by
    funext a
    rw [Int.mul_comm]
  rw [E,L.branch_select]
  unfold slot
  rw [← ind_and]
  apply ind_same
  unfold inBranch same
  exact ⟨fun h=>⟨h.1,h.2.1,h.2.2.symm⟩,fun h=>⟨h.1,h.2.1,h.2.2.symm⟩⟩

theorem branch_double (L : Layout A D) :
    dsum (fun x y=>ind (L.same x y))=sumV (fun a=>L.size a*L.size a) := by
  unfold dsum
  calc
    _ = sumV (fun x=>sumV (fun y=>sumV (fun a=>L.slot a x*L.slot a y))) := by
      simp only [L.branch_pair]
    _ = sumV (fun x=>sumV (fun a=>sumV (fun y=>L.slot a x*L.slot a y))) := by
      apply congrArg sumV
      funext x
      exact sumV_swap _
    _ = sumV (fun a=>sumV (fun x=>sumV (fun y=>L.slot a x*L.slot a y))) := sumV_swap _
    _ = _ := by
      apply congrArg sumV
      funext a
      simp only [sumV_mul]
      change sumV (fun x=>L.slot a x*L.size a)=_
      have ea : (fun x=>L.slot a x*L.size a)=(fun x=>L.size a*L.slot a x) := by funext x; rw [Int.mul_comm]
      rw [ea,sumV_mul]
      rfl

theorem diagonal_count (L : Layout A D) :
    dsum (fun x y=>ind (x=y∧L.isLeaf x))=cnt L.isLeaf := by
  unfold dsum cnt
  apply congrArg sumV
  funext x
  change sumV (fun y=>ind (x=y∧L.isLeaf x))=ind (L.isLeaf x)
  have H : (fun y=>ind (x=y∧L.isLeaf x))=(fun y=>ind (L.isLeaf x)*ind (y=x)) := by
    funext y
    rw [← ind_and]
    apply ind_same
    exact ⟨fun h=>⟨h.2,h.1.symm⟩,fun h=>⟨h.2.symm,h.1⟩⟩
  rw [H,sumV_mul]
  change ind (L.isLeaf x)*cnt (fun y=>y=x)=_
  rw [ind_single,Int.mul_one]

theorem combined_cost (L : Layout A D) :
    L.sideCost false+L.sideCost true=15*cnt L.child+sumV (fun a=>L.size a*L.size a) := by
  unfold sideCost
  rw [← sumV_add]
  have K : ∀ a,ind (L.side a=false)*L.score a+ind (L.side a=true)*L.score a=L.score a := by
    intro a
    cases ee : L.side a <;> simp [ind]
  rw [show (fun a=>ind (L.side a=false)*L.score a+ind (L.side a=true)*L.score a)=L.score from funext K]
  unfold score
  rw [sumV_add,sumV_mul]
  rfl

theorem summed_upper (L : Layout A D) (S : Simple A) (E : Exact A D) :
    twiceWiener D≤2*(434+L.leftCount*L.rightCount-(L.sideCost false+L.sideCost true)) := by
  have H := dsum_le (fun x y=>(D x y:Int)) L.upper (L.pair_upper S E)
  change twiceWiener D≤dsum L.upper at H
  unfold upper at H
  rw [dsum_sub,dsum_sub,dsum_add,dsum_add,dsum_left,dsum_right,
    dsum_mul,dsum_mul,L.cross_count,L.branch_double,L.diagonal_count,L.height_sum E,L.leaves_count E] at H
  rw [L.combined_cost]
  rw [Int.mul_assoc (2:Int) L.leftCount L.rightCount] at H
  omega

theorem bound388 (L : Layout A D) (S : Simple A) (E : Exact A D) :
    twiceWiener D≤776 := by
  have T := L.side_total
  have LF := L.side_cost_bound E false
  have RT := L.side_cost_bound E true
  change 31*(L.leftCount-1)≤4*L.sideCost false at LF
  change 31*(L.rightCount-1)≤4*L.sideCost true at RT
  have W := L.summed_upper S E
  let x := L.leftCount
  let y := L.rightCount
  have eq : x*y+(x-8)*(x-8)=64 := by
    change x+y=16 at T
    rw [show y=16-x by omega]
    grind
  by_cases h : x=8
  · change x+y=16 at T
    have e : y=8 := by omega
    change 31*(x-1)≤_ at LF
    change 31*(y-1)≤_ at RT
    change twiceWiener D≤2*(434+x*y-(L.sideCost false+L.sideCost true)) at W
    rw [h,e] at W
    omega
  · have M : 1≤(x-8)*(x-8) := by
      by_cases t : 8<x
      · have P := Int.mul_le_mul (show 1≤x-8 by omega) (show 1≤x-8 by omega)
          (by decide : (0:Int)≤1) (by omega : 0≤x-8)
        omega
      · have P := Int.mul_le_mul (show 1≤8-x by omega) (show 1≤8-x by omega)
          (by decide : (0:Int)≤1) (by omega : 0≤8-x)
        have R : (8-x)*(8-x)=(x-8)*(x-8) := by grind
        omega
    have cost : 109≤L.sideCost false+L.sideCost true := by omega
    change twiceWiener D≤2*(434+x*y-(L.sideCost false+L.sideCost true)) at W
    omega

end Layout

theorem tree_upper (A : Adj) (D : Metric) (S : Simple A) (E : Exact A D)
    (T : Tree A) (diam : DiameterFive D) : twiceWiener D≤776 := by
  obtain ⟨L⟩ := obtain_layout A D S E T diam
  exact L.bound388 S E

end WienerDiameter
