import QuarterGap
import GenericGapWedge
import GenericPuncturedGrid
import GenericShellCenter
import GridSimilarity1155
import GridWedge1155

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder A359IVT Recovery1155
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 9000000

theorem chord_regular_arcs_near_two_nonadjacent {n : Nat} (P : Polygon n)
    (odd : n%2=1) (hn : 6<n)
    (phaseOrder : ∀ i j,i<j→j≤n→(halfVal P j).x<(halfVal P i).x)
    (phaseAbove : ∀ j,0<j→j<n→0<(halfVal P j).y)
    (phaseDot2 : 0<(halfVal P 2).x)
    (a b : Fin n) (ab : a≠b)
    (h₁ : (((P.dualPhaseOmissions a b).1%n)+1)%n≠(P.dualPhaseOmissions a b).2%n)
    (h₂ : (((P.dualPhaseOmissions a b).2%n)+1)%n≠(P.dualPhaseOmissions a b).1%n)
    (E : PlaneSet) (con : Connected E) (z p q : Point R)
    (zE : E z) (pE : BoxClosure E p) (qE : BoxClosure E q)
    (Eon : ∀ x,E x→(P.chord a b ab).has x) (Ereg : ∀ x,E x→regular P.carriers P.marks x) :
    (p.sub q).normSq ≤ (P.chord a b ab).rsq*(2-2*(halfVal P 2).x) := by
  let A := P.chord a b ab
  let b0 := (P.vert a).sub (P.vert b)
  let c := A.center
  let o := P.dualPhaseOmissions a b
  obtain ⟨k,kb,base⟩ := punctured_good_base (by omega : 3≤n) o.1 o.2
  let b1 := turn b0 (halfVal P k)
  have br : b1.normSq=A.rsq := by
    rw [turn_norm_all1155,halfVal_unit]
    change b0.normSq*1=b0.normSq
    grind only
  have bn : b1.normSq≠0 := by rw [br];have := A.positive;grind only
  let T := gridSimilarity1155 c b1 bn
  let C := T.symm.image E
  have Cnorm (x : Point R) (hx : C x) : x.normSq=1 := by
    change E (T.to x) at hx
    have Pwr := Eon (T.to x) hx
    change ((T.to x).sub c).normSq-A.rsq=0 at Pwr
    rw [show T.to x=c.add (turn b1 x) from gridSimilarity_to1155 _ _ _ _] at Pwr
    have I : ((c.add (turn b1 x)).sub c)=turn b1 x := by
      apply point_ext_rc <;> simp only [Point.add,Point.sub] <;> grind only
    rw [I,turn_norm_all1155,br] at Pwr
    have e : A.rsq*(x.normSq-1)=0 := by grind only
    have f := zero_factor_right _ _ (by have := A.positive;grind only) e
    grind only
  have absent (j : Nat) (jb : j<2*n) (g : puncturedGood n o.1 o.2 j=true) :
      ¬E (c.add (turn b0 (halfVal P j))) := by
    let jj : Fin (2*n) := ⟨j,jb⟩
    have tst := Bool.and_eq_true_iff.mp g
    have no0 : jj.val ≠ o.1 := by
      intro h
      change j=o.1 at h
      rw [h] at tst
      simp at tst
    have no1 : jj.val ≠ o.2 := by
      intro h
      change j=o.2 at h
      rw [h] at tst
      simp at tst
    have obs := P.dualPhasePoint_vertex odd a b ab jj no0 no1
    rw [actual_dual_grid_phase_generic P odd] at obs
    exact fun e=>obs.2 (Ereg _ e)
  have forbid (j : Nat) (jb : j≤n) (flip : Bool)
      (good : puncturedGood n o.1 o.2 (reflectedPhase n k flip j)=true) :
      ¬ C (if flip then conj (halfVal P j) else halfVal P j) := by
    let l := reflectedPhase n k flip j
    have lb : l<2*n := Nat.mod_lt _ (by omega)
    have h := absent l lb good
    intro hc
    change E (T.to _) at hc
    rw [gridSimilarity_to1155,←turn_assoc] at hc
    have gr : turn (halfVal P k) (if flip then conj (halfVal P j) else halfVal P j)
        = halfVal P l := by
      cases flip
      · simp only [Bool.false_eq_true,ite_false]
        rw [←halfVal_add]
        apply halfVal_congr P odd
        dsimp [l,reflectedPhase]
        simp only [Nat.mod_mod]
      · simp only [ite_true]
        rw [←halfVal_complement P odd j (by omega),←halfVal_add]
        apply halfVal_congr P odd
        dsimp [l,reflectedPhase]
        simp only [Nat.mod_mod]
    rw [gr] at hc
    exact h hc
  have g0 (f : Bool) : puncturedGood n o.1 o.2 (reflectedPhase n k f 0)=true := by
    simpa only [puncturedGood,reflected_anchor_zero] using base
  have gn (f : Bool) : puncturedGood n o.1 o.2 (reflectedPhase n k f n)=true := by
    simpa only [puncturedGood,reflected_anchor_end] using base
  have A0 : ¬C Point.one := by
    have l := forbid 0 (by omega) false (g0 false)
    simpa only [Bool.false_eq_true,ite_false,halfVal_zero P odd] using l
  have An : ¬C (⟨-1,0⟩ : Point R) := by
    have l := forbid n (by omega) false (gn false)
    simpa only [Bool.false_eq_true,ite_false,halfVal_odd_period P odd] using l
  have noY (x : Point R) (hx : C x) : x.y≠0 := by
    intro y
    have u := Cnorm x hx
    have S : (x.x-1)*(x.x+1)=0 := by simp only [Point.normSq,y] at u;grind only
    by_cases j : x.x=1
    · have e : x=Point.one := point_ext_rc _ _ j y
      exact A0 (e ▸ hx)
    · have jN : x.x-1≠0 := by intro h;apply j;grind only
      have K := zero_factor_right _ _ jN S
      have kE : x.x= -1 := by grind only
      have e : x=(⟨-1,0⟩ : Point R) := point_ext_rc _ _ kE y
      exact An (e ▸ hx)
  have conC := T.symm.connected_image E con
  let z' := T.inv z
  let p' := T.inv p
  let q' := T.inv q
  have zC : C z' := (T.symm.image_at E z).mpr zE
  have pC : BoxClosure C p' := T.symm.closure_image _ _ pE
  have qC : BoxClosure C q' := T.symm.closure_image _ _ qE
  have sector (f : Bool) (Z : AffineHomeo) (zt : ∀ x,Z.to x=(if f then conj x else x))
      (pos : ∀ x,C x→0<(Z.to x).y) :
      ((Z.to p').sub (Z.to q')).normSq≤2-2*(halfVal P 2).x := by
    let M := Z.image C
    have Mconn := Z.connected_image C conC
    have projected (x : Point R) (xm : M x) : x.normSq=1 ∧ 0<x.y := by
      have Y := Cnorm (Z.inv x) xm
      have N := pos (Z.inv x) xm
      rw [Z.ti] at N
      refine ⟨?_,N⟩
      have v := Z.ti x
      rw [zt] at v
      rw [←v]
      cases f <;> simp only [Bool.false_eq_true,ite_false,ite_true,conj_norm] <;> exact Y
    have excluded (j : Nat) (jb : j≤n) (ad : puncturedGood n o.1 o.2 (reflectedPhase n k f j)=true) :
        ¬M (halfVal P j) := by
      intro ht
      have q := Z.ti (halfVal P j)
      rw [zt] at q
      have E : Z.inv (halfVal P j)=(if f then conj (halfVal P j) else halfVal P j) := by
        cases f
        · simpa only [Bool.false_eq_true,ite_false] using q
        · simp only [ite_true] at q ⊢
          have v := congrArg conj q
          rwa [conj_twice] at v
      change C (Z.inv (halfVal P j)) at ht
      rw [E] at ht
      exact forbid j jb f ad ht
    have W (i j : Nat) (ij : i<j) (jb : j≤n) (bg : j-i≤2) :
        0<(halfVal P i).cross (halfVal P j) ∧ 0≤(halfVal P i).dot (halfVal P j) ∧
        (halfVal P 2).x≤(halfVal P i).dot (halfVal P j) := by
      obtain ⟨d,t⟩ := halfVal_dot_cross P i j (by omega)
      rw [d,t]
      have yp := phaseAbove (j-i) (by omega) (by omega)
      have X : (halfVal P 2).x≤(halfVal P (j-i)).x := by
        by_cases e : j-i=2
        · rw [e];exact Std.le_refl _
        · exact Std.le_of_lt (phaseOrder _ 2 (by omega) (by omega))
      exact ⟨yp,by have := phaseDot2;grind only,X⟩
    refine connected_upper_grid_bound_gap (halfVal P)
      (fun j=>puncturedGood n o.1 o.2 (reflectedPhase n k f j))
      n 2 (halfVal_zero P odd) (halfVal_odd_period P odd) (g0 f) (gn f)
      (fun j _=>halfVal_unit P j) ?_
      (fun a b h hb=>phaseOrder a b h hb)
      (fun i j _ jb gap => QuarterGapPilot.punctured_phase_gap_two (by omega : 3≤n) o.1 o.2 k h₁ h₂ f i j jb gap) _ W M Mconn (Z.to z') (Z.to p') (Z.to q')
      ((Z.image_at C z').mpr zC) (Z.closure_image _ _ pC) (Z.closure_image _ _ qC)
      (fun x m=>(projected x m).1) (fun x m=>(projected x m).2) excluded
    intro j jb
    by_cases l : j=0
    · rw [l,halfVal_zero P odd]
      change (0:R)≤0
      exact Std.le_refl _
    · by_cases r : j=n
      · rw [r,halfVal_odd_period P odd]
        exact Std.le_refl _
      · exact Std.le_of_lt (phaseAbove j (by omega) (by omega))
  let J : AffineHomeo := ⟨id,id,fun _=>rfl,fun _=>rfl,fun _ _ h=>h,fun _ _ h=>h⟩
  have bound : (p'.sub q').normSq≤2-2*(halfVal P 2).x := by
    by_cases hpz : 0<z'.y
    · exact sector false J (fun _=>rfl) (fun x hx=>connected_pos_rigid C Point.y conC (fun _ _ h=>h.2) noY z' x zC hx hpz)
    · have nz : z'.y<0 := by have := noY z' zC;grind only
      have sol := sector true conjugateIso1155 (fun _=>rfl) (fun x hx=>by
        have V := connected_neg_rigid C Point.y conC (fun _ _ h=>h.2) noY z' x zC hx nz
        change 0< -x.y
        grind only)
      change ((conj p').sub (conj q')).normSq≤_ at sol
      rwa [conjugate_distance1155] at sol
  have D := similarity_distance1155 c b1 p' q' bn
  change ((T.to (T.inv p)).sub (T.to (T.inv q))).normSq=b1.normSq*(p'.sub q').normSq at D
  rw [T.ti,T.ti,br] at D
  rw [D]
  have mulB := mul_nonneg (show 0≤A.rsq by have := A.positive;grind only)
    (show 0≤(2-2*(halfVal P 2).x)-(p'.sub q').normSq by grind only)
  grind only

#print axioms chord_regular_arcs_near_two_nonadjacent
end GeneralOddShell
