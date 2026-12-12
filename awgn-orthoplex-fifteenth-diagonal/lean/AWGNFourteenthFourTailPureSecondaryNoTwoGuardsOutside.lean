import AWGNFourteenthFourTailPureTriangleNoTwoExteriorGuards

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)

theorem FourteenthLowFamilyLabelsSevenResidual.four_tail_two_orthogonal_covers_no_two_exterior_guards {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (ha : B.a=4) (hb : B.b=2)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (j k : Fin B.q) (jz : (P.cov j).pk.weight=0) (kz : (P.cov k).pk.weight=0)
    (jk : dot (P.cov j).pk.val (P.cov k).pk.val=0)
    (jg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (kg : ∀ d,dot (P.cov k).pk.val (v (B.D d))=0) :
    False := by
  let U := fun _ : Fin 1=>(P.cov j).pk.val
  let V := fun _ : Fin 1=>(P.cov k).pk.val
  have unit z (zero : (P.cov z).pk.weight=0) : CoordinateIndependent (fun _ : Fin 1=>(P.cov z).pk.val) := by
    obtain ⟨a,na⟩ := physical_covering_val_nonzero_of_weight_zero (P.cov z).pk zero
    intro c cc t
    have zz := cc a
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at zz
    have t0 : t=0 := Subsingleton.elim _ _
    subst t
    have ne : (P.cov z).pk.val a≠0 := na
    grind only
  let I : Fin 2→Fin B.q := Fin.cases j (fun _ : Fin 1=>k)
  have UF : joinVectors U V=(fun i : Fin 2=>(P.cov (I i)).pk.val) := by
    funext i
    rcases (by decide : ∀ i : Fin 2,i=0∨i=1) i with rfl|rfl <;> rfl
  have ind := AwgnFieldProjection.independent_orthogonal_join U V (unit j jz) (unit k kz) (fun _ _=>jk)
  exact B.four_tail_pure_triangle_no_two_exterior_guards ha hb P y yl I (UF ▸ ind) (fun i d=>
    Fin.cases (motive:=fun i=>dot (P.cov (I i)).pk.val (v (B.D d))=0) (jg d) (fun _=>kg d) i)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
