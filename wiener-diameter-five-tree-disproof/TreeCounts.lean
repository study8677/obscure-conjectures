import FiniteSums

namespace WienerDiameter
namespace Layout
variable {A : Adj} {D : Metric}

noncomputable def leftCount (L : Layout A D) : Int := cnt (fun v=>L.side v=false)
noncomputable def rightCount (L : Layout A D) : Int := cnt (fun v=>L.side v=true)
noncomputable def slot (L : Layout A D) (a x : V) : Int := ind (L.inBranch a x)
noncomputable def size (L : Layout A D) (a : V) : Int := sumV (L.slot a)
noncomputable def score (L : Layout A D) (a : V) : Int :=
  15*ind (L.child a)+L.size a*L.size a
noncomputable def sideCost (L : Layout A D) (s : Bool) : Int :=
  sumV (fun a=>ind (L.side a=s)*L.score a)

theorem c_ne_d (L : Layout A D) : L.c≠L.d := by
  intro e
  have H := L.cut.c_side
  rw [e,L.cut.d_side] at H
  contradiction

theorem no_root (L : Layout A D) (E : Exact A D) (x : V) :
    L.nonroot x ↔ x≠L.c ∧ x≠L.d := by
  have H : L.h x=0 ↔ x=L.root x := distance_zero A D E _ _
  unfold nonroot
  cases e : L.side x
  · have r : L.root x=L.c := by unfold root; rw [e]; rfl
    have nd : x≠L.d := by intro Q; rw [Q,L.cut.d_side] at e; contradiction
    rw [r] at H
    constructor
    · exact fun h=>⟨fun e=> by have h0 := H.mpr e; omega,nd⟩
    · exact fun h => by have U : L.h x≠0 := fun z=>h.1 (H.mp z); omega
  · have r : L.root x=L.d := by unfold root; rw [e]; rfl
    have nc : x≠L.c := by intro Q; rw [Q,L.cut.c_side] at e; contradiction
    rw [r] at H
    constructor
    · exact fun h=>⟨nc,fun e=> by have h0 := H.mpr e; omega⟩
    · exact fun h => by have U : L.h x≠0 := fun z=>h.2 (H.mp z); omega

theorem side_total (L : Layout A D) : L.leftCount+L.rightCount=16 := by
  unfold leftCount rightCount cnt
  rw [← sumV_add]
  have E : (fun x=>ind (L.side x=false)+ind (L.side x=true))=(fun (_ : V)=>1) := by
    funext x
    cases e : L.side x <;> simp [ind]
  rw [E,sumV_const]
  rfl

theorem total_nonroot (L : Layout A D) (E : Exact A D) : cnt L.nonroot=14 := by
  classical
  have H : (fun x=>ind (L.nonroot x))=
      (fun x=>1-ind (x=L.c)-ind (x=L.d)) := by
    funext x
    rw [ind_same _ _ (L.no_root E x)]
    by_cases c : x=L.c
    · have d : x≠L.d := fun y=>L.c_ne_d (c.symm.trans y)
      rw [ind_no (fun h : x≠L.c∧x≠L.d=>h.1 c),ind_yes c,ind_no d]
      decide
    · by_cases d : x=L.d
      · rw [ind_no (fun h : x≠L.c∧x≠L.d=>h.2 d),ind_no c,ind_yes d]
        decide
      · rw [ind_yes (show x≠L.c∧x≠L.d from ⟨c,d⟩),ind_no c,ind_no d]
        decide
  unfold cnt
  rw [H,sumV_sub,sumV_sub,sumV_const]
  change 16*1-cnt (fun x=>x=L.c)-cnt (fun x=>x=L.d)=14
  rw [ind_single,ind_single]
  decide

theorem side_nonroot (L : Layout A D) (E : Exact A D) (s : Bool) :
    cnt (fun x=>L.nonroot x∧L.side x=s)=cnt (fun x=>L.side x=s)-1 := by
  classical
  let r := if s then L.d else L.c
  have rs : L.side r=s := by
    cases s <;> simp [r,L.cut.c_side,L.cut.d_side]
  have H : (fun x=>ind (L.nonroot x∧L.side x=s))=
      (fun x=>ind (L.side x=s)-ind (x=r)) := by
    funext x
    by_cases e : L.side x=s
    · have rt : L.root x=r := by unfold root r;rw [e]
      have z : L.h x=0 ↔ x=r := by
        change D x (L.root x)=0 ↔ _
        rw [rt]
        exact distance_zero A D E _ _
      by_cases ex : x=r
      · have U : ¬L.nonroot x := by unfold nonroot; have := z.mpr ex; omega
        rw [ind_no (fun h : L.nonroot x∧L.side x=s=>U h.1),ind_yes e,ind_yes ex]
        decide
      · have U : L.nonroot x := by unfold nonroot; have h : L.h x≠0 := fun w=>ex (z.mp w);omega
        simp [ind,U,e,ex]
    · have ex : x≠r := fun xR=>e (xR ▸ rs)
      simp [ind,e,ex]
  unfold cnt
  rw [H,sumV_sub]
  change sumV _-cnt (fun x=>x=r)=sumV _-1
  rw [ind_single]

theorem height_sum (L : Layout A D) (E : Exact A D) :
    sumV (fun x=>(L.h x:Int))=28-cnt L.child := by
  have H : ∀ x,(L.h x:Int)=2*ind (L.nonroot x)-ind (L.child x) := by
    intro x
    have B := L.depth_limit x
    have C : L.h x=0 ∨ L.h x=1 ∨ L.h x=2 := by omega
    rcases C with H|H|H <;> simp [nonroot,child,H,ind]
  rw [show (fun x=>(L.h x:Int))=(fun x=>2*ind (L.nonroot x)-ind (L.child x)) from funext H,
    sumV_sub,sumV_mul]
  change 2*cnt L.nonroot-cnt L.child=28-cnt L.child
  rw [total_nonroot L E]
  rfl

theorem leaves_count (L : Layout A D) (E : Exact A D) :
    cnt L.isLeaf=14-cnt L.child := by
  have H : ∀ x,ind (L.isLeaf x)=ind (L.nonroot x)-ind (L.child x) := by
    intro x
    have B := L.depth_limit x
    have C : L.h x=0 ∨ L.h x=1 ∨ L.h x=2 := by omega
    rcases C with H|H|H <;> simp [nonroot,child,isLeaf,H,ind]
  unfold cnt
  rw [show (fun x=>ind (L.isLeaf x))=(fun x=>ind (L.nonroot x)-ind (L.child x)) from funext H,sumV_sub]
  change cnt L.nonroot-cnt L.child=14-cnt L.child
  rw [total_nonroot L E]

theorem branch_select (L : Layout A D) (f : V→Int) (x : V) :
    sumV (fun a=>f a*L.slot a x)=ind (L.nonroot x)*f (L.b x) := by
  classical
  have H : ∀ a,f a*L.slot a x=(ind (L.nonroot x)*f (L.b x))*ind (a=L.b x) := by
    intro a
    by_cases e : a=L.b x
    · subst a
      have K : L.inBranch (L.b x) x ↔ L.nonroot x := by simp [inBranch]
      rw [slot,ind_same _ _ K,ind_yes rfl,Int.mul_one,Int.mul_comm]
    · have F : ¬L.inBranch a x := fun u=>e u.2.symm
      rw [slot,ind_no F,ind_no e,Int.mul_zero,Int.mul_zero]
  rw [show (fun a=>f a*L.slot a x)=(fun a=>(ind (L.nonroot x)*f (L.b x))*ind (a=L.b x)) from funext H,
    sumV_mul]
  change ind (L.nonroot x)*f (L.b x)*cnt (fun a=>a=L.b x)=_
  rw [ind_single,Int.mul_one]

theorem size_on_side (L : Layout A D) (E : Exact A D) (s : Bool) :
    sumV (fun a=>ind (L.side a=s)*L.size a)=cnt (fun a=>L.side a=s)-1 := by
  calc
    _ = sumV (fun a=>sumV (fun x=>ind (L.side a=s)*L.slot a x)) := by
      simp only [sumV_mul,size]
    _ = sumV (fun x=>sumV (fun a=>ind (L.side a=s)*L.slot a x)) := sumV_swap _
    _ = sumV (fun x=>ind (L.nonroot x)*ind (L.side (L.b x)=s)) := by
      apply congrArg sumV
      funext x
      exact branch_select L (fun a=>ind (L.side a=s)) x
    _ = cnt (fun x=>L.nonroot x∧L.side x=s) := by
      unfold cnt
      apply congrArg sumV
      funext x
      rw [L.branch_side,ind_and]
    _ = _ := L.side_nonroot E s

theorem no_size_nonchild (L : Layout A D) (a : V) (na : ¬L.child a) : L.size a=0 := by
  have H : ∀ x,L.slot a x=0 := by
    intro x
    apply ind_no
    intro h
    exact na (h.2 ▸ L.child_of_nonroot x h.1)
  unfold size
  rw [show L.slot a=(fun (_ : V)=>0) from funext H,sumV_const]
  rfl

theorem individual_cost (L : Layout A D) (a : V) : 31*L.size a≤4*L.score a := by
  classical
  by_cases E : L.child a
  · unfold score
    rw [ind_yes E]
    let b := L.size a
    change 31*b≤4*(15*1+b*b)
    have P : 0≤(b-4)*(4*b-15) := by
      by_cases h : 4≤b
      · exact Int.mul_nonneg (by omega) (by omega)
      · have H : 0≤(4-b)*(15-4*b) := Int.mul_nonneg (by omega) (by omega)
        have G : (b-4)*(4*b-15)=(4-b)*(15-4*b) := by grind
        rwa [G]
    grind
  · rw [score,L.no_size_nonchild a E,ind_no E]
    decide

theorem side_cost_bound (L : Layout A D) (E : Exact A D) (s : Bool) :
    31*(cnt (fun a=>L.side a=s)-1)≤4*L.sideCost s := by
  rw [← L.size_on_side E s]
  unfold sideCost
  rw [← sumV_mul,← sumV_mul]
  apply sumV_le
  intro a
  have P := L.individual_cost a
  have U := Int.mul_le_mul_of_nonneg_left P (ind_nonneg (L.side a=s))
  simpa only [Int.mul_left_comm] using U

end Layout
end WienerDiameter
