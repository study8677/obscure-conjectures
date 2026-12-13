import OrderedGridSigns
import SharedAnchorGrid

namespace A359009.SharedAnchorSigns

open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords
open A359009.RadicalPower A359009.OrderedGridSigns A359009.AnchorIntersections
open A359009.SharedAnchorGrid OrderedRing

attribute [local instance] Ring.intCast Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_quarter_det (u d : ComplexPair R) : dot u (quarter d)=det d u := by
  simp only [dot_formula,quarter_re,quarter_im,det]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_by_normal (d L u v : ComplexPair R) (hp : dot d L=0) :
    (norm d*norm d)*(dot u L*dot v L) =
      (norm d*norm L)*(det d u*det d v) := by
  have H (x : ComplexPair R) : norm d*dot x L=det d x*dot L (quarter d) := by
    have xH := dot_decomp x d L
    rw [hp,dot_quarter_det,dot_symm (quarter d) L] at xH
    grind
  have K := dot_sq_decomp L d
  rw [dot_symm L d,hp] at K
  calc
    _ = (norm d*dot u L)*(norm d*dot v L) := by grind
    _ = (dot L (quarter d)*dot L (quarter d))*(det d u*det d v) := by rw [H u,H v]; grind
    _ = _ := by rw [K]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_mul_move (D u L : ComplexPair R) : dot (D*u) L=dot u (conj D*L) := by
  simp only [dot_formula,re_mul,im_mul,re_conj,im_conj]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
def chart (a b w : ComplexPair R) : ComplexPair R := a+b+(b-a)*w

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem chart_on (a b w : ComplexPair R) (hw : norm w=1) : residual a b (chart a b w)=0 := by
  rw [residual,circle_residual,show chart a b w-(a+b)=(b-a)*w by unfold chart; grind,norm_prod,hw]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem chart_one (a b : ComplexPair R) : chart a b 1=b+b := by unfold chart; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem chart_neg_one (a b : ComplexPair R) : chart a b (-1)=a+a := by unfold chart; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem anchored_residual (a b v w : ComplexPair R) (hw : norm w=1) :
    residual b v (chart a b w) = 2*dot (w-1) (conj (b-a)*(a-v)) := by
  have F := radical_residual a b b v (chart a b w)
  rw [chart_on _ _ _ hw,show a+b-b-v=a-v by grind] at F
  have H := radical_residual a b b v (b+b)
  have hc := chart_one a b
  have Hb : residual a b (b+b)=0 := by
    rw [← hc]
    exact chart_on a b 1 (by change (1:R)*1+0*0=1; grind)
  have Hv : residual b v (b+b)=0 := by
    unfold residual
    simp only [dot_formula,re_sub,im_sub]
    grind
  rw [Hb,Hv,show a+b-b-v=a-v by grind] at H
  have EQ : (b-a)*(w-1)=chart a b w-(b+b) := by unfold chart; grind
  rw [← dot_mul_move,EQ,dot_sub]
  grind

theorem anchored_opposite_power (a b v w₀ w₁ w₂ : ComplexPair R)
    (hab : a≠b) (hav : a≠v) (h₀ : norm w₀=1) (h₁ : norm w₁=1) (h₂ : norm w₂=1)
    (zero : residual b v (chart a b w₀)=0)
    (detprod : det (w₀-1) (w₁-1)*det (w₀-1) (w₂-1)<0) :
    residual b v (chart a b w₁)*residual b v (chart a b w₂)<0 := by
  let L := conj (b-a)*(a-v)
  let d := w₀-1
  have Lne : L≠0 := by
    intro h
    rcases no_zero_divisors _ _ h with hh|hh
    · have hz := congrArg norm hh
      rw [norm_conj] at hz
      have z : norm (0:ComplexPair R)=0 := by change (0:R)*0+0*0=0; grind
      have e := zero_of_norm_zero _ (hz.trans z)
      exact hab (by grind)
    · exact hav (by grind)
  have dne : d≠0 := by
    intro h
    change det d (w₁-1)*det d (w₂-1)<0 at detprod
    rw [h] at detprod
    unfold det at detprod
    change (0*(w₁-1).im-0*(w₁-1).re)*(0*(w₂-1).im-0*(w₂-1).re)<0 at detprod
    grind
  have Ln := norm_pos_of_ne_zero L Lne
  have dn := norm_pos_of_ne_zero d dne
  have Hp := anchored_residual a b v w₀ h₀
  change residual b v (chart a b w₀)=2*dot d L at Hp
  rw [zero] at Hp
  have hZ : dot d L=0 := by grind
  have Eq := dot_by_normal d L (w₁-1) (w₂-1) hZ
  have Hneg : (norm d*norm L)*(det d (w₁-1)*det d (w₂-1))<0 :=
    mul_neg_of_pos_of_neg (mul_pos dn Ln) detprod
  have Hlt : (norm d*norm d)*(dot (w₁-1) L*dot (w₂-1) L)<0 :=
    Eq ▸ Hneg
  have xy : dot (w₁-1) L*dot (w₂-1) L<0 := by
    by_cases H : 0≤dot (w₁-1) L*dot (w₂-1) L
    · have E := mul_nonneg (show 0≤norm d*norm d by
        exact Std.le_of_lt (mul_pos dn dn)) H
      grind
    · grind
  rw [anchored_residual _ _ _ _ h₁,anchored_residual _ _ _ _ h₂]
  change (2*dot (w₁-1) L)*(2*dot (w₂-1) L)<0
  have EQ : (2*dot (w₁-1) L)*(2*dot (w₂-1) L)=4*(dot (w₁-1) L*dot (w₂-1) L) := by grind
  rw [EQ]
  exact mul_neg_of_pos_of_neg (by grind) xy

theorem det_opposite (P : Int → R × R) (n w x y : Int)
    (h0 : P 0=(1,0)) (ha : ∀ e f, P (e+f)=OrderedCircle.cmul (P e) (P f))
    (hu : ∀ e, OrderedCircle.normSq (P e).1 (P e).2=1)
    (hp : ∀ e, 0<e → e<2*n → 0<(P e).2)
    (x₀ : 0<x) (xᵦ : x<2*n) (y₀ : 0<y) (yᵦ : y<2*n)
    (h : StrictBetween w x y) :
    det (circleZ P w-1) (circleZ P x-1)*det (circleZ P w-1) (circleZ P y-1)<0 := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have X := grid_det_positive P n x w h0 ha hu hp x₀ h1 (by omega)
    have Y := grid_det_positive P n w y h0 ha hu hp (by omega) h2 yᵦ
    rw [det_swap (circleZ P w-1) (circleZ P x-1)]
    exact mul_neg_of_neg_of_pos (by grind) Y
  · have X := grid_det_positive P n w x h0 ha hu hp (by omega) h2 xᵦ
    have Y := grid_det_positive P n y w h0 ha hu hp y₀ h1 (by omega)
    rw [det_swap (circleZ P w-1) (circleZ P y-1)]
    exact mul_neg_of_pos_of_neg X (by grind)

theorem hit_of_grid (P : Int → R × R) (n i j : Int)
    (h0 : P 0=(1,0)) (hN : P (n+n)=(-1,0))
    (ha : ∀ e f, P (e+f)=OrderedCircle.cmul (P e) (P f))
    (hu : ∀ e, OrderedCircle.normSq (P e).1 (P e).2=1)
    (hp : ∀ e, 0<e → e<2*n → 0<(P e).2)
    (n0 : 0<n) (nodd : n%2=1)
    (i0 : 0<i) (ib : i<n) (j0 : 0<j) (jb : j<n)
    (h : Hit n i j) :
    let z := circleZ P
    let A := z 0
    let B := z (2*i)
    let C := z (2*j)
    ∃ v : Int, 0<v ∧ v<n ∧ v≠i ∧
      let V := z (2*v)
      residual B V (A+A)*residual B V (twiceMeet A B C)<0 := by
  obtain ⟨w,w0,wb,we,wn,bt⟩ := h
  obtain ⟨v,v0,vb,vi,vd⟩ := label_representative n0 w0 wb we i0 ib wn
  let z := circleZ P
  let A := z 0
  let B := z (2*i)
  let C := z (2*j)
  let V := z (2*v)
  let l := landing n j
  have z0 : z 0=1 := by unfold z circleZ; rw [show (0:Int)+0=0 by omega,h0]; rfl
  have zn : z n=(-1:ComplexPair R) := by
    unfold z circleZ
    rw [hN]
    apply ext
    · rfl
    · change (0:R)= -0; grind
  have z_unit (k : Int) : norm (z k)=1 := hu (k+k)
  have hP : ∀ e, 0<e → e<n+n → 0<(P e).2 := fun e e0 eB=> hp e e0 (by omega)
  have nonzero_idx (k : Int) (k0 : 0<k) (kb : k<n) : z (2*k)≠z 0 := by
    rw [z0]
    exact circleZ_nontrivial P n _ hN ha hP (by omega) (by omega)
  have hAB : A≠B := Ne.symm (nonzero_idx i i0 ib)
  have hAV : A≠V := Ne.symm (nonzero_idx v v0 vb)
  have hW : z (2*(v-i))=z w := by
    apply (circleZ_eq_iff_div P n _ _ n0 h0 hN ha hu hP).2
    exact vd
  have hJ : z (n+2*j)=z l := circleZ_reduce P n _ hN ha
  have lpos : 0<l := by
    by_cases hs : 2*j<n
    · change 0<landing n j; rw [landing_upper j0 hs]; omega
    · change 0<landing n j; rw [landing_lower (by omega) jb]; omega
  have lbound : l<2*n := Int.emod_lt_of_pos _ (by omega)
  have E1 := (indexed_grids P n 0 i j h0 hN ha hu).1
  change twiceMeet A B C=A+B+(B-A)*z (n+2*(j-0)) at E1
  rw [show j-0=j by omega,hJ] at E1
  have E2 := (indexed_grids P n 0 i v h0 hN ha hu).2
  change twiceMeet B A V=A+B+(B-A)*z (2*(v-i)) at E2
  rw [hW] at E2
  have hwitness : residual B V (chart A B (z w))=0 := by
    have S := twice_on_second B A V (z_unit (2*i)) (z_unit 0)
    change residual B V (twiceMeet B A V)=0 at S
    rwa [E2] at S
  have detP := det_opposite P n w n l h0 ha hu hp n0 (by omega) lpos lbound bt
  have result := anchored_opposite_power A B V (z w) (z n) (z l) hAB hAV
    (z_unit w) (z_unit n) (z_unit l) hwitness detP
  change twiceMeet A B C=chart A B (z l) at E1
  rw [zn,chart_neg_one,← E1] at result
  exact ⟨v,v0,vb,vi,result⟩

/-- Shared-anchor crossing pairs have a third diameter circle, on one of the two
non-shared endpoints, with strict opposite powers at their crossing points. -/
theorem shared_anchor_witness (P : Int → R × R) (n i j : Int)
    (h0 : P 0=(1,0)) (hN : P (n+n)=(-1,0))
    (ha : ∀ e f, P (e+f)=OrderedCircle.cmul (P e) (P f))
    (hu : ∀ e, OrderedCircle.normSq (P e).1 (P e).2=1)
    (hp : ∀ e, 0<e → e<2*n → 0<(P e).2)
    (hn : n%2=1) (hn3 : 3≤n) (hi0 : 0<i) (hib : i<n) (hj0 : 0<j) (hjb : j<n) (hij : i≠j) :
    let A := circleZ P 0
    let B := circleZ P (2*i)
    let C := circleZ P (2*j)
    (∃ v : Int, 0<v ∧ v<n ∧ v≠i ∧
      let V := circleZ P (2*v)
      residual B V (A+A)*residual B V (twiceMeet A B C)<0) ∨
    (∃ v : Int, 0<v ∧ v<n ∧ v≠j ∧
      let V := circleZ P (2*v)
      residual C V (A+A)*residual C V (twiceMeet A B C)<0) := by
  rcases one_hit hn hn3 hi0 hib hj0 hjb hij with H|H
  · exact .inl (hit_of_grid P n i j h0 hN ha hu hp (by omega) hn hi0 hib hj0 hjb H)
  · right
    have W := hit_of_grid P n j i h0 hN ha hu hp (by omega) hn hj0 hjb hi0 hib H
    obtain ⟨v,v0,vb,ve,V⟩ := W
    refine ⟨v,v0,vb,ve,?_⟩
    dsimp only at V ⊢
    have eq := twiceMeet_swap (circleZ P 0) (circleZ P (2*i)) (circleZ P (2*j))
      (show norm (circleZ P 0)=1 from hu (0+0))
    rwa [eq]

end A359009.SharedAnchorSigns

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    unless env.isImportedConst name do
      if let .axiomInfo _ := info then throwError "unexpected custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
