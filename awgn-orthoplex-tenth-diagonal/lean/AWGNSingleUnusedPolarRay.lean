import AWGNTwoPolarSingleSupportCoordinates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum)

theorem two_polar_negative_combination_perp_is_single_ray {d : Nat}
    (D : Fin 2→Fin d→R) (dp : ∀ i,0<dot (D i) (D i))
    (off : ∀ i j,i≠j→dot (D i) (D j)=0)
    (a : Fin 2) (x : Fin d→R) (xa : dot (D a) x=0)
    (c : Fin 2→R) (c0 : ∀ a,0≤c a)
    (xe : x=(fun j=> -(coordinates D c j))) :
    ∃ r:R,0≤r ∧ ∀ j,x j= -(r*D (other_polar_label a) j) := by
  have zero : c a=0 := by
    have Z := xa
    rw [xe,show (fun j=> -(coordinates D c j))=(fun j=>(-1:R)*coordinates D c j) by funext j;grind only,
      dot_scale_right_real,AwgnFieldProjection.dot_coordinates] at Z
    have sum : finSum (fun i=>c i*dot (D a) (D i))=c a*dot (D a) (D a) := by
      have eq : (fun i=>c i*dot (D a) (D i))=(fun i=>if i=a then c a*dot (D a) (D a) else 0) := by
        funext i
        split
        · rename_i h;subst i;rfl
        · rename_i h;rw [off a i (Ne.symm h),AwgnFieldToolkit.mul_zero]
      rw [eq,AwgnFieldProjection.finSum_single (fun _=>c a*dot (D a) (D a))]
    rw [sum] at Z
    by_cases W : c a=0
    · exact W
    · have cP := c0 a
      have P := dp a
      have H := AwgnFieldToolkit.mul_pos (show 0<c a by grind only) P
      grind only
  have other_other : ∀ i : Fin 2,other_polar_label (other_polar_label i)=i := by decide
  have z : c (other_polar_label (other_polar_label a))=0 := by rwa [other_other]
  refine ⟨c (other_polar_label a),c0 _,?_⟩
  intro j
  rw [xe,two_polar_coordinates_singleton D c _ z]


theorem two_polar_active_perp_negative_inactive_ray {h : Nat}
    (Head : Fin h→Fin (h+2)→R) (HI : CoordinateIndependent Head)
    (D : Fin 2→Fin (h+2)→R) (DI : CoordinateIndependent D)
    (Dn : ∀ i j,dot (Head i) (D j)=0)
    (dp : ∀ i,0<dot (D i) (D i))
    (off : ∀ i j,i≠j→dot (D i) (D j)=0)
    (a : Fin 2) (x : Fin (h+2)→R)
    (xn : ∀ i,dot (Head i) x=0) (xa : dot (D a) x=0)
    (xb : dot (D (other_polar_label a)) x≤0) :
    ∃ c:R,0≤c ∧ ∀ j,x j= -(c*D (other_polar_label a) j) := by
  have pol i : dot (D i) x≤0 := by
    rcases two_polar_label_covers a i with h|h
    · rw [h,xa];exact AwgnFieldToolkit.le_refl
    · rwa [h]
  obtain ⟨c,c0,xe,_⟩ := ambient_full_polar_negative_cone Head HI D DI Dn
    (fun i j h=>by rw [off i j h];exact AwgnFieldToolkit.le_refl) x xn pol
  exact two_polar_negative_combination_perp_is_single_ray D dp off a x xa c c0 xe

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
