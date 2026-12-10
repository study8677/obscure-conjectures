import AWGNPhysicalMixedOwnerDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum finSum_zero)

theorem orthogonal_residual_absorbs_source_rows {r n d : Nat}
    (E : Fin n→Fin d→R) (h : CoordinateIndependent E)
    (p : Fin r→Fin n) (F : Fin r→Fin d→R) (hi : CoordinateIndependent F)
    (fp : ∀ i,F i=E (p i))
    (x : Fin d→R) :
    orthogonalResidual E h (orthogonalResidual F hi x)=orthogonalResidual E h x := by
  let Z := orthogonalResidual E h (orthogonalResidual F hi x)
  let c := projectionCoefficients F hi x
  let q := projectionCoefficients E h (orthogonalResidual F hi x)
  let embed := fun j=>finSum (fun i=>if p i=j then c i else 0)
  have A : coordinates E embed=coordinates F c := by
    funext j
    change finSum (fun l=>finSum (fun i=>if p i=l then c i else 0)*E l j)=finSum (fun i=>c i*F i j)
    have P : (fun l=>finSum (fun i=>if p i=l then c i else 0)*E l j)=
        (fun l=>finSum (fun i=>(if p i=l then c i else 0)*E l j)) := by
      funext l
      have J : (fun i=> (if p i=l then c i else 0)*E l j)=
          (fun i=>E l j*(if p i=l then c i else 0)) := by
        funext i
        grind only
      rw [J,AwgnFieldProjection.finSum_scale]
      grind only
    rw [P,AwgnFieldProjection.finSum_swap]
    congr
    funext i
    have J : (fun l=>(if p i=l then c i else 0)*E l j)=(fun l=>if l=p i then c i*E (p i) j else 0) := by
      funext l
      by_cases K : l=p i
      · subst l; simp
      · simp [K,Ne.symm K,AwgnFieldToolkit.zero_mul]
    rw [J,AwgnFieldProjection.finSum_single,fp]
  have S : coordinates E (fun i=>q i+embed i)=fun j=>coordinates E q j+coordinates E embed j := by
    funext j
    unfold coordinates
    have J : (fun i=>(q i+embed i)*E i j)=(fun i=>q i*E i j+embed i*E i j) := by funext i;grind only
    rw [J,AwgnFieldProjection.finSum_add]
  symm
  apply orthogonal_residual_unique E h x Z (fun j=>q j+embed j)
  · rw [S,A]
    funext j
    change (x j-coordinates F c j)-coordinates E q j=x j-(coordinates E q j+coordinates F c j)
    grind only
  · exact orthogonal_residual_spec E h _

/-- Enlarging the owner frame does not change a macro's compact limit
when its compact normalized projection is perpendicular to every row of
the enlarged limiting frame. -/
theorem enlarged_frame_preserves_compact_macro {r n d : Nat}
    (E : Nat→Fin n→Fin d→R) (E0 : Fin n→Fin d→R)
    (h : ∀ t,CoordinateIndependent (E t)) (h0 : CoordinateIndependent E0)
    (F : Nat→Fin r→Fin d→R) (hi : ∀ t,CoordinateIndependent (F t)) (p : Fin r→Fin n)
    (fp : ∀ t i,F t i=E t (p i))
    (X : Nat→Fin d→R) (w : Nat→R) (v : Fin d→R)
    (E_L : ∀ i j,RealConverges (fun t=>E t i j) (E0 i j))
    (L : ∀ j,RealConverges (fun t=>w t*orthogonalResidual (F t) (hi t) (X t) j) (v j))
    (V0 : ∀ i,dot (E0 i) v=0) :
    ∀ j,RealConverges (fun t=>w t*orthogonalResidual (E t) (h t) (X t) j) (v j) := by
  let Y := fun t=>orthogonalResidual (F t) (hi t) (X t)
  have B := moving_residual_limit E E0 (fun t j=>w t*Y t j) v h0 E_L L V0
  intro j
  have J := B j
  have Eq : (fun t=>movingResidual E (fun t j=>w t*Y t j) t j)=
      (fun t=>w t*orthogonalResidual (E t) (h t) (X t) j) := by
    funext t
    rw [moving_residual_eq_registered E _ t (h t),fixed_frame_residual_scale]
    unfold Y
    rw [orthogonal_residual_absorbs_source_rows (E t) (h t) p (F t) (hi t) (fp t)]
  rwa [Eq] at J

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
