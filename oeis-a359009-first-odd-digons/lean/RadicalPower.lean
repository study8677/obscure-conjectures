import Lean
import UnlabelledChords

namespace A359009.RadicalPower

open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords
attribute [local instance] Ring.intCast Semiring.natCast
variable {R : Type} [Field R]

def quarter (x : ComplexPair R) : ComplexPair R := ⟨-x.im,x.re⟩

theorem dot_decomp (x b m : ComplexPair R) :
    norm b*dot x m=dot x b*dot b m+dot x (quarter b)*dot (quarter b) m := by
  unfold quarter norm OrderedCircle.normSq
  simp only [dot_formula]
  grind

theorem dot_sq_decomp (x b : ComplexPair R) :
    dot x (quarter b)*dot x (quarter b)=norm b*norm x-dot x b*dot x b := by
  unfold quarter norm OrderedCircle.normSq
  simp only [dot_formula]
  grind

def residual (a b x : ComplexPair R) : R := dot (x-(a+a)) (x-(b+b))

theorem radical_residual (a b c d x : ComplexPair R) :
    residual c d x-residual a b x =
      2*(dot x (a+b-c-d)-2*(dot a b-dot c d)) := by
  unfold residual
  simp only [dot_formula,re_sub,im_sub,re_add,im_add]
  grind

def centerTerm (b c m : ComplexPair R) (t u : R) : R :=
  norm b*(dot c m-u)+t*dot b m

theorem crossing_power_product (x y b c m : ComplexPair R) (t u r2 : R)
    (hx : dot (x-c) b=t) (hy : dot (y-c) b=t)
    (hX : norm (x-c)=r2) (hs : dot (y-c) (quarter b)= -dot (x-c) (quarter b)) :
    (norm b*norm b)*((dot x m-u)*(dot y m-u)) =
      centerTerm b c m t u * centerTerm b c m t u -
        (norm b*r2-t*t)*(dot (quarter b) m*dot (quarter b) m) := by
  let s := dot (x-c) (quarter b)
  have aux (z : ComplexPair R) (hz : dot (z-c) b=t) :
      norm b*(dot z m-u)=centerTerm b c m t u+dot (z-c) (quarter b)*dot (quarter b) m := by
    have H := dot_decomp (z-c) b m
    rw [hz, dot_sub] at H
    unfold centerTerm
    grind
  have X := aux x hx
  have Y := aux y hy
  rw [hs] at Y
  have hss := dot_sq_decomp (x-c) b
  rw [hX,hx] at hss
  change s*s = _ at hss
  change norm b*(dot x m-u)=centerTerm b c m t u+s*dot (quarter b) m at X
  change norm b*(dot y m-u)=centerTerm b c m t u+(-s)*dot (quarter b) m at Y
  calc
    _ = (norm b*(dot x m-u))*(norm b*(dot y m-u)) := by grind
    _ = _ := by rw [X,Y,← hss]; grind

theorem opposite_projection (x y b c : ComplexPair R) (t r2 : R) (hn : norm b ≠ 0)
    (hd : x≠y) (hx : dot (x-c) b=t) (hy : dot (y-c) b=t)
    (hX : norm (x-c)=r2) (hY : norm (y-c)=r2) :
    dot (y-c) (quarter b)= -dot (x-c) (quarter b) := by
  let u := dot (x-c) (quarter b)
  let v := dot (y-c) (quarter b)
  have U := dot_sq_decomp (x-c) b
  have V := dot_sq_decomp (y-c) b
  rw [hX,hx] at U
  rw [hY,hy] at V
  have hu : u*u = v*v := U.trans V.symm
  have hdet : det b (quarter b)≠0 := by
    have D : det b (quarter b)=norm b := by
      unfold det quarter norm OrderedCircle.normSq
      grind
    rwa [D]
  have huv : u≠v := by
    intro h
    have Eq := intersect_unique b (quarter b) (x-c) (y-c) hdet (hx.trans hy.symm) h
    exact hd (by grind)
  have hh : (u-v)*(u+v)=0 := by grind
  have hs : u+v=0 := by grind
  change v= -u
  grind

theorem evaluated_power_product (a b c d e f x y : ComplexPair R)
    (htwo : (2:R) ≠ 0) (hs : norm (a+b-c-d) ≠ 0) (hd : x≠y)
    (hxA : residual a b x=0) (hxB : residual c d x=0)
    (hyA : residual a b y=0) (hyB : residual c d y=0) :
    let N := a+b-c-d
    let M := a+b-e-f
    let U := a+b
    let t := 2*(dot a b-dot c d)-dot U N
    let u := 2*(dot a b-dot e f)
    let K := centerTerm N U M t u
    (norm N*norm N)*(residual e f x*residual e f y) =
      4*(K*K-(norm N*norm (b-a)-t*t)*(dot (quarter N) M*dot (quarter N) M)) := by
  let N := a+b-c-d
  let M := a+b-e-f
  let U := a+b
  let t := 2*(dot a b-dot c d)-dot U N
  let u := 2*(dot a b-dot e f)
  have constraint (z : ComplexPair R) (h1 : residual a b z=0) (h2 : residual c d z=0) :
      dot (z-U) N=t := by
    have C := radical_residual a b c d z
    rw [h1,h2] at C
    unfold t
    rw [dot_sub]
    change 0-0=2*(dot z N-2*(dot a b-dot c d)) at C
    grind
  have norm_circle (z : ComplexPair R) (h : residual a b z=0) :
      norm (z-U)=norm (b-a) := by
    unfold residual at h
    simp only [dot_formula,norm,OrderedCircle.normSq,re_sub,im_sub,re_add,im_add,U] at h ⊢
    grind
  have witness (z : ComplexPair R) (h : residual a b z=0) :
      residual e f z=2*(dot z M-u) := by
    have hh := radical_residual a b e f z
    rw [h] at hh
    change residual e f z-0=2*(dot z M-u) at hh
    grind
  have P := opposite_projection x y N U t (norm (b-a)) hs hd
    (constraint x hxA hxB) (constraint y hyA hyB) (norm_circle x hxA) (norm_circle y hyA)
  have F := crossing_power_product x y N U M t u (norm (b-a))
    (constraint x hxA hxB) (constraint y hyA hyB) (norm_circle x hxA) P
  dsimp only
  change (norm N*norm N)*(residual e f x*residual e f y)=_
  rw [witness x hxA,witness y hyA]
  grind

end A359009.RadicalPower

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
