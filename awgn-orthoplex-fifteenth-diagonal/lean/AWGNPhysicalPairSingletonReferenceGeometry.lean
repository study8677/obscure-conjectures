import AWGNPhysicalTwoPairInitialPackets
import AWGNSecondPhysicalNormalLimits
import AWGNBoundedMacroTwoPolars

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent orthogonal_independent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

theorem physical_raw_inverse_limit_normal {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (Z : Nat→CentroidBlock m→Fin d→R)
    (s : Nat→R) (Q : R)
    (shr : ∀ i,RealConverges (fun t=>s t*centroidRawProfile (Z t (o i))) 0)
    (D : CentroidBlock m) (v : Fin d→R)
    (vl : ∀ j,RealConverges (fun t=>rawCentroidInverse Z t D*Z t D j) (v j))
    (cross : ∀ t i,realAbs (dot (Z t D) (W t i))≤
      (Q*s t)*centroidRawProfile (Z t D)*centroidRawProfile (Z t (o i))) :
    ∀ i,dot (W0 i) v=0 := by
  have M : RealConverges (fun t=>rawCentroidInverse Z t D*centroidRawProfile (Z t D)) 1 := by
    have E : (fun t=>rawCentroidInverse Z t D*centroidRawProfile (Z t D))=(fun _=>1) :=
      funext (fun t=>compact_weight_profile_mass _ _)
    rw [E]
    exact limit_const 1
  have reorder (q s a b : R) : (q*s)*a*b=q*(s*b)*a := by grind only
  exact normalized_physical_owner_orthogonality W W0 WL (fun t i=>centroidRawProfile (Z t (o i)))
    s Q shr (fun t=>Z t D) (fun t=>rawCentroidInverse Z t D) (fun t=>centroidRawProfile (Z t D)) v 1
    (fun t=>le_of_lt (compact_weight_positive _ _)) M vl
    (fun t i=>by rw [←reorder];exact cross t i)

theorem physical_finite_inverse_limit_identification {m d : Nat}
    (Z : Nat→CentroidBlock m→Fin d→R) (D : CentroidBlock m) (ω : R) (v f : Fin d→R)
    (wL : RealConverges (fun t=>rawCentroidInverse Z t D) ω)
    (vL : ∀ j,RealConverges (fun t=>rawCentroidInverse Z t D*Z t D j) (v j))
    (fL : ∀ j,RealConverges (fun t=>Z t D j) (f j)) :
    v=(fun j=>ω*f j) :=
  funext (fun j=>limit_unique _ _ _ (vL j) (limit_mul _ _ _ _ wL (fL j)))

theorem physical_finite_limit_normal_of_scaled {n d : Nat}
    (W0 : Fin n→Fin d→R) (ω : R) (op : 0<ω) (f : Fin d→R)
    (normal : ∀ i,dot (W0 i) (fun j=>ω*f j)=0) :
    ∀ i,dot (W0 i) f=0 := by
  intro i
  have H := normal i
  rw [dot_scale_right_real] at H
  have D := div_mul_cancel (a:=1) (show ω≠0 by grind only)
  have C := congrArg (fun x:R=>(1/ω)*x) H
  grind only

theorem physical_finite_limit_opposite_pair_orthogonal {m d : Nat}
    (Z : Nat→CentroidBlock m→Fin d→R) (A : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (v : Fin 2→Fin d→R) (f : Fin d→R) (c : R) (cp : 0<c) (K : R)
    (op : ∀ j,v 1 j= -(c*v 0 j))
    (wL : ∀ i,RealConverges (fun t=>rawCentroidInverse Z t (A i)) 0)
    (vL : ∀ i j,RealConverges (fun t=>rawCentroidInverse Z t (A i)*Z t (A i) j) (v i j))
    (fL : ∀ j,RealConverges (fun t=>Z t D j) (f j))
    (cap : ∀ t i,dot (Z t (A i)) (Z t D)≤K) :
    dot (v 0) f=0 := by
  have h j := projected_polar_from_diverging_anchor (fun t=>Z t (A j)) (fun t=>Z t D)
    (fun t=>rawCentroidInverse Z t (A j)) (v j) f K (fun t=>le_of_lt (compact_weight_positive _ _))
    (wL j) (vL j) fL (fun t=>cap t j)
  have H0 := h 0
  have H1 := h 1
  have E : v 1=(fun j=>(-c)*v 0 j) := by funext j;rw [op];grind only
  rw [E,dot_scale_left_real] at H1
  by_cases H : dot (v 0) f=0
  · exact H
  · have S := mul_pos cp (show 0< -(dot (v 0) f) by grind only)
    grind only

theorem three_orthogonal_reference_independent {d : Nat} (u v w : Fin d→R)
    (up : 0<dot u u) (vp : 0<dot v v) (wp : 0<dot w w)
    (uv : dot u v=0) (uw : dot u w=0) (vw : dot v w=0) :
    CoordinateIndependent (Fin.cases u (Fin.cases v (fun _ : Fin 1=>w))) := by
  let E : Fin 3→Fin d→R := Fin.cases u (Fin.cases v (fun _ : Fin 1=>w))
  have M (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
    have H := i.isLt
    rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with h|h|h
    · left;exact Fin.ext h
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  apply orthogonal_independent E
  · intro i
    rcases M i with h|h|h <;> subst i
    · change dot u u≠0;grind only
    · change dot v v≠0;grind only
    · change dot w w≠0;grind only
  · intro i j ne
    rcases M i with h|h|h <;> rcases M j with z|z|z <;> subst i <;> subst j
    · exact False.elim (ne rfl)
    · exact uv
    · exact uw
    · change dot v u=0;rw [dot_comm];exact uv
    · exact False.elim (ne rfl)
    · exact vw
    · change dot w u=0;rw [dot_comm];exact uw
    · change dot w v=0;rw [dot_comm];exact vw
    · exact False.elim (ne rfl)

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
