import AWGNEighthPairTwoPolarThreeSpace
import AWGNTriangleSingletonReferenceBasis

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent coordinates)

theorem gram_det_independent_pair {d : Nat} (p q : Fin d→R)
    (det : 0<dot p p*dot q q-dot p q*dot p q) :
    CoordinateIndependent (Fin.cases p (fun _ : Fin 1=>q)) := by
  intro c hz i
  have H0 : (fun j=>c 0*p j+c 1*q j)=(fun _=>0) := by
    funext j
    have z := hz j
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at z
    exact z
  have J := congrArg (fun y=>dot p y) H0
  have K := congrArg (fun y=>dot q y) H0
  rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real,AwgnFieldProjection.dot_zero_right] at J K
  rw [dot_comm q p] at K
  let D := dot p p*dot q q-dot p q*dot p q
  have dn : D≠0 := by have T : 0<D := det;grind only
  have U := AwgnFieldToolkit.div_mul_cancel (a:=1) dn
  have c0 : c 0=0 := by
    have E : c 0*D=0 := by dsimp [D];grind only
    have L := congrArg (fun x:R=>(1/D)*x) E
    grind only
  have c1 : c 1=0 := by
    have E : c 1*D=0 := by dsimp [D];grind only
    have L := congrArg (fun x:R=>(1/D)*x) E
    grind only
  refine Fin.cases c0 (fun j=>?_) i
  have e : j.succ=(1:Fin 2) := Fin.ext (by have T:=j.isLt;change j.val+1=1;omega)
  rwa [e]

set_option maxHeartbeats 2300000 in
theorem single_macro_two_polar_three_space_dispatch {h k : Nat}
    (E : Fin h→Fin (h+3)→R) (Ei : CoordinateIndependent E)
    (U P : Nat→Fin (h+3)→R) (F : Nat→Fin k→Fin (h+3)→R)
    (ω K : R) (w : Nat→R) (x p q : Fin (h+3)→R) (z : Fin k→Fin (h+3)→R)
    (ω0 : 0≤ω) (w0 : ∀ t,0≤w t) (wL : RealConverges w ω)
    (xL : ∀ j,RealConverges (fun t=>w t*P t j) (x j))
    (zL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (xn : ∀ j,dot (E j) x=0) (pn : ∀ j,dot (E j) p=0) (qn : ∀ j,dot (E j) q=0)
    (zn : ∀ i j,dot (E j) (z i)=0)
    (mass : ω+coordSize x=1)
    (px : dot p x≤0) (qx : dot q x≤0) (pq : dot p q≤0)
    (pz : ∀ i,dot p (z i)≤0) (qz : ∀ i,dot q (z i)≤0)
    (det : 0<dot p p*dot q q-dot p q*dot p q)
    (UF : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K) :
    HasTargetDotEdges k (fun t=>Fin.cases (U t) (F t)) ∨
    HasTargetDotEdges k F ∨
    (ω=0 ∧ 0<dot x x ∧
      ∃ a b:R,0≤a ∧ 0≤b ∧ ∀ j,x j= -(a*p j+b*q j)) := by
  obtain ⟨D,pres,ind⟩ := fixed_normal_subspace_dot_compression E Ei
  let W : Fin 2→Fin (h+3)→R := Fin.cases p (fun _ : Fin 1=>q)
  have Wn i : ∀ j,dot (E j) (W i)=0 := Fin.cases pn (fun _=>qn) i
  have Wi : CoordinateIndependent W := gram_det_independent_pair p q det
  have Woff i j (ne : i≠j) : dot (W i) (W j)≤0 := by
    revert ne
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact fun H=>False.elim (H rfl)
    · exact fun _=>pq
    · intro _;change dot q p≤0;rw [dot_comm];exact pq
    · exact fun H=>False.elim (H (congrArg Fin.succ (Subsingleton.elim i j)))
  have Wzx i j : dot (W i) (z j)≤0 := Fin.cases (pz j) (fun _=>qz j) i
  by_cases ωp : 0<ω
  · left
    let y := fun j=>x j/ω
    have yL j := recovery_limit_when_weight_positive _ _ _ _ ωp wL (xL j)
    have yEq : y=(fun j=>(1/ω)*x j) := by funext j;dsimp [y];grind only
    have yn j : dot (E j) y=0 := by rw [yEq,dot_scale_right_real,xn,AwgnFieldToolkit.mul_zero]
    let Z : Fin (k+1)→Fin (h+3)→R := Fin.cases y z
    have ZN i : ∀ j,dot (E j) (Z i)=0 := Fin.cases yn zn i
    apply two_polar_three_space_bounded_selector _ (fun i=>D (Z i)) (fun i=>D (W i)) (ind W Wn Wi)
    · intro i j ne;rw [pres _ _ (Wn i)];exact Woff _ _ ne
    · intro i j
      rw [pres _ _ (Wn i)]
      refine Fin.cases ?_ (Wzx i) j
      change dot (W i) y≤0
      rw [yEq,dot_scale_right_real]
      have H : dot (W i) x≤0 := Fin.cases px (fun _=>qx) i
      have V := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ ωp))
        (show 0≤ -(dot (W i) x) by grind only)
      grind only
    · intro i j ne
      rw [pres _ _ (ZN i)]
      exact bounded_insert_score_limits U P F y z K yL zL UF i j ne
  · have ωz : ω=0 := by grind only
    have x0 : 0<dot x x := centroid_heavy_self_positive _
      (by simpa only [ωz,AwgnFieldToolkit.zero_add] using mass)
    have wZ : RealConverges w 0 := by simpa only [ωz] using wL
    have xz i : dot x (z i)≤0 :=
      compact_relative_polar_with_finite _ P (fun t=>F t i) w K x (z i) (UF i) w0 wZ xL (zL i)
    let V : Fin 3→Fin (h+3)→R := Fin.cases x W
    have Vn i : ∀ j,dot (E j) (V i)=0 := Fin.cases xn Wn i
    by_cases Vi : CoordinateIndependent V
    · right;left
      apply three_polar_three_space_independent_selector F (fun i=>D (z i)) (fun i=>D (V i)) (ind V Vn Vi)
      · intro i j ne
        rw [pres _ _ (Vn i)]
        revert ne
        refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
        · exact fun H=>False.elim (H rfl)
        · intro _
          change dot x (W j)≤0
          rw [dot_comm]
          exact Fin.cases px (fun _=>qx) j
        · exact fun _=>Fin.cases px (fun _=>qx) i
        · exact fun ne=>Woff _ _ (fun e=>ne (congrArg Fin.succ e))
      · intro i j
        rw [pres _ _ (Vn i)]
        exact Fin.cases (xz j) (fun i=>Wzx i j) i
      · intro i j _
        rw [pres _ _ (zn i)]
        exact limit_dot _ _ _ _ (zL i) (zL j)
    · exact Or.inr (Or.inr ⟨ωz,x0,nonacute_three_polar_dependent_span p q x pq det px qx Vi⟩)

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
