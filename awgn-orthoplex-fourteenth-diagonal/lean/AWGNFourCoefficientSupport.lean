import AWGNPositiveNonacuteTripleBasis

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

theorem awgn_coordinates_two {d : Nat} (V : Fin 2→Fin d→R) (c : Fin 2→R) (u : Fin d) :
    coordinates V c u=c 0*V 0 u+c 1*V 1 u := by
  unfold coordinates
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  rfl

theorem awgn_coordinates_three {d : Nat} (V : Fin 3→Fin d→R) (c : Fin 3→R) (u : Fin d) :
    coordinates V c u=c 0*V 0 u+c 1*V 1 u+c 2*V 2 u := by
  unfold coordinates
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have a : (0:Fin 2).succ=(1:Fin 3) := rfl
  have b : (0:Fin 1).succ.succ=(2:Fin 3) := rfl
  rw [a,b]
  grind only

theorem awgn_normalize_quad (a b c d x y z w : R) (ap : 0<a)
    (rel : a*x+b*y+c*z+d*w=0) : x+(b/a)*y+(c/a)*z+(d/a)*w=0 := by
  have an : a≠0 := by grind only
  have E := AwgnFieldToolkit.div_mul_cancel (a:=b) an
  have F := AwgnFieldToolkit.div_mul_cancel (a:=c) an
  have G := AwgnFieldToolkit.div_mul_cancel (a:=d) an
  have I := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) an
  have H : (x+(b/a)*y+(c/a)*z+(d/a)*w)*a=0 := by grind only
  have J := congrArg (fun q:R=>q*(1/a)) H
  grind only

theorem awgn_div_zero_num (a : R) (ap : 0<a) : (0:R)/a=0 := by
  have an : a≠0 := by grind only
  have h := AwgnFieldToolkit.div_mul_cancel (a:=(0:R)) an
  have g := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) an
  have k := congrArg (fun x:R=>x*(1/a)) h
  grind only

theorem awgn_add_eq_zero_negative (x y : R) (h : x+y=0) : x= -y := by grind only
theorem awgn_add_three_regroup (x y z : R) (h : x+y+z=0) : x+(y+z)=0 := by grind only

private theorem awgn_fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have h : i.val<3 := i.isLt
  by_cases iz : i.val=0
  · exact Or.inl (Fin.ext iz)
  by_cases io : i.val=1
  · exact Or.inr (Or.inl (Fin.ext io))
  exact Or.inr (Or.inr (Fin.ext (show i.val=2 by omega)))

theorem awgn_dependent_macro_two_guards {d : Nat} (x y z : Fin d→R)
    (xy : dot x y≤0) (xz : dot x z≤0) (yz : dot y z≤0)
    (ind : CoordinateIndependent (Fin.cases y (fun _ : Fin 1=>z)))
    (dep : ¬CoordinateIndependent (Fin.cases x (Fin.cases y (fun _ : Fin 1=>z)))) :
    ∃ a b : R,0≤a ∧ 0≤b ∧ ∀ u,x u+a*y u+b*z u=0 := by
  let W : Fin 3→Fin d→R := Fin.cases x (Fin.cases y (fun _ : Fin 1=>z))
  have off i j (ne : i≠j) : dot (W i) (W j)≤0 := by
    rcases awgn_fin3_cases i with rfl|rfl|rfl <;> rcases awgn_fin3_cases j with rfl|rfl|rfl
    · exact False.elim (ne rfl)
    · exact xy
    · exact xz
    · change dot y x≤0
      rwa [AwgnFieldProjection.dot_comm]
    · exact False.elim (ne rfl)
    · exact yz
    · change dot z x≤0
      rwa [AwgnFieldProjection.dot_comm]
    · change dot z y≤0
      rwa [AwgnFieldProjection.dot_comm]
    · exact False.elim (ne rfl)
  obtain ⟨c,c0,cp,ce,_,_⟩ := dependent_nonacute_has_positive_support W off dep
  have rel u : c 0*x u+c 1*y u+c 2*z u=0 := by
    have H := congrFun ce u
    rwa [awgn_coordinates_three] at H
  have p : 0<c 0 := by
    apply Classical.byContradiction
    intro n
    have cz : c 0=0 := by have e:=c0 0;grind only
    let e : Fin 2→R := Fin.cases (c 1) (fun _=>c 2)
    have ker u : coordinates (Fin.cases y (fun _ : Fin 1=>z)) e u=0 := by
      rw [awgn_coordinates_two]
      have H := rel u
      rwa [cz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at H
    have J := ind e ker
    have J1 : c 1=0 := J 0
    have J2 : c 2=0 := J 1
    obtain ⟨i,ip⟩ := cp
    rcases awgn_fin3_cases i with rfl|rfl|rfl <;> grind only
  have np (q : R) (q0 : 0≤q) : 0≤q/c 0 := by
    by_cases qp : 0<q
    · exact AwgnFieldToolkit.le_of_lt (dual_positive_quantities_nonzero _ _ qp p).2.2.2
    · have qz : q=0 := by grind only
      rw [qz,awgn_div_zero_num _ p]
      exact AwgnFieldToolkit.le_refl
  refine ⟨c 1/c 0,c 2/c 0,np _ (c0 1),np _ (c0 2),?_⟩
  intro u
  have H : c 0*x u+c 1*y u+c 2*z u+(0:R)*x u=0 := by
    rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero]; exact rel u
  have G := awgn_normalize_quad _ _ _ _ _ _ _ _ p H
  rwa [awgn_div_zero_num _ p,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at G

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
