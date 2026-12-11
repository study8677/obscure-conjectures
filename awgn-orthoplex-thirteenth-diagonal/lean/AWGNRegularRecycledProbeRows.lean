import AWGNRegularReblendPriorRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum joinVectors)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 9900000 in
theorem regular_recycled_probe_rows {a h d : Nat}
    (AA : Nat→Fin a→Fin d→R) (B : Nat→Fin d→R)
    (E : Fin h→Fin d→R) (v : Fin d→R)
    (D : Nat→Fin h→Fin a→R) (g q z : Nat→R) (α α' : Nat→Fin a→R) (β : Nat→R)
    (gp : ∀ t,0<g t) (qp : ∀ t,0<q t) (zp : ∀ t,0<z t)
    (ap : ∀ t i,0<α t i) (ap' : ∀ t i,0<α' t i) (bp : ∀ t,0<β t)
    (box : ∀ t i,α t i≤2*α' t i)
    (gap : RealConverges (fun t=>g t/q t) 0) (c : R) (cp : 0<c)
    (bL : RealConverges (fun t=>q t*β t/z t) c)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (AA t) (D t i) j) (E i j))
    (vL : ∀ j,RealConverges (fun t=>z t*B t j) (v j))
    (room : ∀ j i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤M) :
    let W := fun t=>appendReservedOwner (AA t) (B t)
    let raw := fun t=>appendReservedOwner (α' t) (β t)
    let total := fun t=>finSum (raw t)
    let η := fun t i=>raw t i/total t
    let rate := fun t=>q t*total t
    ∃ D' : Nat→Fin (h+1)→Fin (a+1)→R,
      (∀ i j,RealConverges (fun t=>coordinates (W t) (D' t i) j)
        (appendReservedOwner E v i j)) ∧
      ∀ j i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D' t j i/(rate t*η t i))≤M := by
  intro W raw total η rate
  have nP t : 0<total t := by
    have A := AwgnFieldProjection.finSum_nonneg (α' t) (fun i=>le_of_lt (ap' t i))
    dsimp only [total,raw]
    rw [appended_reserved_owner_mass]
    have B:=bp t
    grind only
  have e t i : rate t*η t i=q t*raw t i := by
    have X := div_mul_cancel (a:=raw t i) (show total t≠0 by have H:=nP t;grind only)
    dsimp only [rate,η]
    grind only
  have pos t i : 0<η t i := by
    have rawp : 0<raw t i := Fin.addCases (motive:=fun i=>0<raw t i)
      (fun i=>by simpa only [raw,append_reserved_owner_left] using ap' t i)
      (fun i=>by simpa only [raw,append_reserved_owner_right] using bp t) i
    exact (dual_positive_quantities_nonzero _ _ rawp (nP t)).2.2.2
  have gp' t : 0<rate t := mul_pos (qp t) (nP t)
  have mass t : rate t*η t (Fin.natAdd a (0:Fin 1))=q t*β t := by rw [e];simp only [raw,append_reserved_owner_right]
  let last := Fin.natAdd a (0:Fin 1)
  let probe := fun t l=>if l=last then z t else (0:RatCompletion)
  let D' := fun t=>appendReservedOwner (fun i=>appendReservedOwner (D t i) (0:RatCompletion)) (probe t)
  have vc := singleton_probe_row_has_prior_room W last z rate η v c cp zp gp' pos
    (by simpa only [last,mass] using bL) (fun j=>by simpa only [W,last,append_reserved_owner_right] using vL j)
  have past j i := regular_prior_pair_signed_room_compared (fun t=>D t j i) g
    (fun t=>α t i) (fun t=>α' t i) gp (fun t=>ap t i) (fun t=>ap' t i) (fun t=>box t i) (room j i)
  have switched := many_atom_signed_room_refine D g q α' gp qp ap' gap past
  refine ⟨D',?_,?_⟩
  · intro i j
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>coordinates (W t) (D' t i) j)
      (appendReservedOwner E v i j)) ?_ ?_ i
    · intro i
      simp only [D',append_reserved_owner_left]
      have Eq t : coordinates (W t) (appendReservedOwner (D t i) 0) j=coordinates (AA t) (D t i) j := by
        show coordinates (joinVectors (AA t) (fun _ : Fin 1=>B t)) (Fin.addCases (D t i) (fun _ : Fin 1=>0)) j=_
        rw [joined_atom_coordinates]
        simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
      simpa only [Eq] using EL i j
    · intro i
      simpa only [D',append_reserved_owner_right,probe] using vc.1 j
  · intro j
    refine Fin.addCases (motive:=fun j=>∀ i,∃ M:RatCompletion,0≤M ∧ ∃ N,∀ t,N≤t→
      realAbs (D' t j i/(rate t*η t i))≤M) ?_ ?_ j
    · intro j i
      refine Fin.addCases (motive:=fun i=>∃ M:RatCompletion,0≤M ∧ ∃ N,∀ t,N≤t→realAbs
        (D' t (Fin.castAdd 1 j) i/(rate t*η t i))≤M) ?_ ?_ i
      · intro i
        obtain ⟨N,H⟩ := (switched j i).2
        refine ⟨2,by grind only,N,fun t ht=>?_⟩
        rw [e]
        simpa only [D',raw,append_reserved_owner_left] using H t ht
      · intro i
        refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
        simp only [D',append_reserved_owner_left,append_reserved_owner_right]
        have Z : (0:RatCompletion)/(rate t*η t (Fin.natAdd a i))=0 := by grind only
        rw [Z]
        unfold realAbs
        split <;> grind only
    · intro j i
      simpa only [D',append_reserved_owner_right,probe] using vc.2 i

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
