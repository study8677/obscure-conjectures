import GridSimilarity1155
import ShellCarrier1155
import MarkerPhase1155
import GridWedge1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder A359IVT
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

theorem phase_mark_above1155 (P : Polygon 1155) (S : Covers N1155.seedBox (P.gen.scalePow (N1155.seedScale:R)))
    (checked : ∀ j,0<j→j<1155→0<(phaseHighBox j).y.lo) (j : Nat) (a : 0<j) (b : j<1155) :
    0<(phaseValue P.gen j).y := by
  have v := (phaseHighBox_sound P.gen S j).2.1
  have p : 0<((phaseHighBox j).y.lo:R) := pos_intCast_of_pos _ (checked j a b)
  have k : 0<(N1155.seedScale:R) := pos_intCast_of_pos _ (by decide)
  exact scaled_pos_cut1155 _ _ k (by change _≤(N1155.seedScale:R)*(phaseValue P.gen j).y at v;grind only)

theorem phase_dot_small1155 (P : Polygon 1155) (S : Covers N1155.seedBox (P.gen.scalePow (N1155.seedScale:R))) :
    0<(phaseValue P.gen 3).x := by
  have v := (phaseHighBox_sound P.gen S 3).1.1
  have p : 0<((phaseHighBox 3).x.lo:R) := pos_intCast_of_pos _ (by decide +kernel)
  have k : 0<(N1155.seedScale:R) := pos_intCast_of_pos _ (by decide)
  exact scaled_pos_cut1155 _ _ k (by change _≤(N1155.seedScale:R)*(phaseValue P.gen 3).x at v;grind only)

theorem chord_regular_arcs_near1155 (P : Polygon 1155)
    (S : Covers N1155.seedBox (P.gen.scalePow (N1155.seedScale:R)))
    (phaseStrict : ∀ j<1155,(phaseHighBox (j+1)).x.hi<(phaseHighBox j).x.lo)
    (phaseY : ∀ j,0<j→j<1155→0<(phaseHighBox j).y.lo)
    (a b : Fin 1155) (ab : a≠b) (E : PlaneSet) (con : Connected E) (z p q : Point R)
    (zE : E z) (pE : BoxClosure E p) (qE : BoxClosure E q)
    (Eon : ∀ x,E x→(P.chord a b ab).has x) (Ereg : ∀ x,E x→regular P.carriers P.marks x) :
    (p.sub q).normSq ≤ (P.chord a b ab).rsq*(2-2*(phaseValue P.gen 3).x) := by
  let A := P.chord a b ab
  let b0 := (P.vert a).sub (P.vert b)
  let c := A.center
  let o := P.dualPhaseOmissions a b
  obtain ⟨k,kb,base⟩ := punctured_good_base1155 o.1 o.2
  let b1 := turn b0 (phaseValue P.gen k)
  have br : b1.normSq=A.rsq := by
    rw [turn_norm_all1155,phase_unit_1155]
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
  have absent (j : Nat) (jb : j<2310) (g : puncturedGood1155 o.1 o.2 j=true) :
      ¬E (c.add (turn b0 (phaseValue P.gen j))) := by
    let jj : Fin 2310 := ⟨j,jb⟩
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
    have obs := P.dualPhasePoint_vertex (by decide) a b ab jj no0 no1
    rw [actual_dual_grid_phase1155] at obs
    exact fun e=>obs.2 (Ereg _ e)
  have forbid (j : Nat) (jb : j≤1155) (flip : Bool)
      (good : puncturedGood1155 o.1 o.2 (reflectedPhase1155 k flip j)=true) :
      ¬ C (if flip then conj (phaseValue P.gen j) else phaseValue P.gen j) := by
    let l := reflectedPhase1155 k flip j
    have lb : l<2310 := Nat.mod_lt _ (by decide)
    have h := absent l lb good
    intro hc
    change E (T.to _) at hc
    rw [gridSimilarity_to1155,←turn_assoc] at hc
    have gr : turn (phaseValue P.gen k) (if flip then conj (phaseValue P.gen j) else phaseValue P.gen j)
        = phaseValue P.gen l := by
      cases flip
      · simp only [Bool.false_eq_true,ite_false]
        rw [←phase_add_1155]
        apply phase_congr_mod1155
        dsimp [l,reflectedPhase1155]
        simp only [Nat.mod_mod]
      · simp only [ite_true]
        rw [←phase_add_conj1155 P j (by omega),←phase_add_1155]
        apply phase_congr_mod1155
        dsimp [l,reflectedPhase1155]
        simp only [Nat.mod_mod]
    rw [gr] at hc
    exact h hc
  have g0 (f : Bool) : puncturedGood1155 o.1 o.2 (reflectedPhase1155 k f 0)=true := by
    unfold puncturedGood1155 reflectedPhase1155 at *
    cases f <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      (have D : (k+2310)%2310%1155=k%1155 := by omega) <;>
      (have U : (k+0)%2310%1155=k%1155 := by omega) <;> simpa only [D,U] using base
  have gn (f : Bool) : puncturedGood1155 o.1 o.2 (reflectedPhase1155 k f 1155)=true := by
    unfold puncturedGood1155 reflectedPhase1155 at *
    cases f <;>
      simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      (have D : (k+1155)%2310%1155=k%1155 := by omega) <;>
      simpa only [show 2310-1155=1155 by decide,D] using base
  have A0 : ¬C Point.one := by
    have l := forbid 0 (by omega) false (g0 false)
    simpa only [Bool.false_eq_true,ite_false,phase_start_zero1155] using l
  have An : ¬C (⟨-1,0⟩ : Point R) := by
    have l := forbid 1155 (by omega) false (gn false)
    simpa only [Bool.false_eq_true,ite_false,phase_odd_period_1155] using l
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
      ((Z.to p').sub (Z.to q')).normSq≤2-2*(phaseValue P.gen 3).x := by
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
    have excluded (j : Nat) (jb : j≤1155) (ad : puncturedGood1155 o.1 o.2 (reflectedPhase1155 k f j)=true) :
        ¬M (phaseValue P.gen j) := by
      intro ht
      have q := Z.ti (phaseValue P.gen j)
      rw [zt] at q
      have E : Z.inv (phaseValue P.gen j)=(if f then conj (phaseValue P.gen j) else phaseValue P.gen j) := by
        cases f
        · simpa only [Bool.false_eq_true,ite_false] using q
        · simp only [ite_true] at q ⊢
          have v := congrArg conj q
          rwa [conj_twice] at v
      change C (Z.inv (phaseValue P.gen j)) at ht
      rw [E] at ht
      exact forbid j jb f ad ht
    have W (i j : Nat) (ij : i<j) (jb : j≤1155) (bg : j-i≤3) :
        0<(phaseValue P.gen i).cross (phaseValue P.gen j) ∧ 0≤(phaseValue P.gen i).dot (phaseValue P.gen j) ∧
        (phaseValue P.gen 3).x≤(phaseValue P.gen i).dot (phaseValue P.gen j) := by
      obtain ⟨d,t⟩ := phase_dot_cross_1155 P i j (by omega)
      rw [d,t]
      have yp := phase_mark_above1155 P S phaseY (j-i) (by omega) (by omega)
      have X : (phaseValue P.gen 3).x≤(phaseValue P.gen (j-i)).x := by
        by_cases e : j-i=3
        · rw [e];exact Std.le_refl _
        · exact Std.le_of_lt (strictly_decreasing_phase1155 P.gen S phaseStrict _ 3 (by omega) (by omega))
      exact ⟨yp,by have := phase_dot_small1155 P S;grind only,X⟩
    refine connected_upper_grid_bound1155 (phaseValue P.gen)
      (fun j=>puncturedGood1155 o.1 o.2 (reflectedPhase1155 k f j))
      1155 (phase_start_zero1155 P) (phase_odd_period_1155 P) (g0 f) (gn f)
      (fun j _=>phase_unit_1155 P j) ?_
      (fun a b h hb=>strictly_decreasing_phase1155 P.gen S phaseStrict a b h hb)
      (punctured_phase_max_gap1155 o.1 o.2 k f) _ W M Mconn (Z.to z') (Z.to p') (Z.to q')
      ((Z.image_at C z').mpr zC) (Z.closure_image _ _ pC) (Z.closure_image _ _ qC)
      (fun x m=>(projected x m).1) (fun x m=>(projected x m).2) excluded
    intro j jb
    by_cases l : j=0
    · rw [l,phase_start_zero1155]
      change (0:R)≤0
      exact Std.le_refl _
    · by_cases r : j=1155
      · rw [r,phase_odd_period_1155]
        exact Std.le_refl _
      · exact Std.le_of_lt (phase_mark_above1155 P S phaseY j (by omega) (by omega))
  let J : AffineHomeo := ⟨id,id,fun _=>rfl,fun _=>rfl,fun _ _ h=>h,fun _ _ h=>h⟩
  have bound : (p'.sub q').normSq≤2-2*(phaseValue P.gen 3).x := by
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
    (show 0≤(2-2*(phaseValue P.gen 3).x)-(p'.sub q').normSq by grind only)
  grind only

#print axioms chord_regular_arcs_near1155
end Recovery1155
