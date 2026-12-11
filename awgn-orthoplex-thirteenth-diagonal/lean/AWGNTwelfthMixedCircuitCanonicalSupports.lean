import AWGNTwelfthFirstMixedGuardFamilyRoutes
import AWGNTwelfthRankThreeOneGuardTripleEnergy
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent finSum)

private theorem fin2_cases : ∀ a : Fin 2,a=0 ∨ a=1 := by decide
private theorem fin3_cases : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2 := by decide

theorem positive_pair_from_two_rows {d z : Nat} (D : Fin z→Fin d→R)
    (I : Fin 2→Fin z) (c : Fin 2→R) (cp : ∀ i,0<c i)
    (cz : coordinates (fun i=>D (I i)) c=(fun _=>0))
    (a b : Fin 2) (ne : a≠b) :
    PositivePairCancellation (D (I a)) (D (I b)) := by
  refine ⟨c a,c b,cp a,cp b,fun j=>?_⟩
  have E := congrFun cz j
  change finSum (fun i : Fin 2=>c i*D (I i) j)=0 at E
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at E
  change c 0*D (I 0) j+c 1*D (I 1) j=0 at E
  rcases fin2_cases a with rfl|rfl <;> rcases fin2_cases b with rfl|rfl
  · exact (ne rfl).elim
  · exact E
  · grind only
  · exact (ne rfl).elim

theorem positive_pair_ratio {d : Nat} {X Y : Fin d→R} (p : PositivePairCancellation X Y) :
    ∃ r:R,0<r ∧ ∀ a,X a+r*Y a=0 := by
  obtain ⟨a,b,ap,bp,e⟩ := p
  refine ⟨b/a,(dual_positive_quantities_nonzero _ _ bp ap).2.2.2,fun u=>?_⟩
  have Q := awgn_normalize_quad a b 0 0 (X u) (Y u) 0 0 ap
    (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using e u)
  simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using Q

theorem one_guard_positive_pair_support {d z : Nat} (G : Fin d→R) (X : Fin z→Fin d→R)
    (I : Fin 2→Fin (z+1)) (Ii : Function.Injective I) (c : Fin 2→R) (cp : ∀ i,0<c i) :
    let D : Fin (z+1)→Fin d→R := Fin.cases G X
    coordinates (fun i=>D (I i)) c=(fun _=>0) →
    (∃ a b : Fin z,a≠b ∧ (∀ j : Fin z,j=a ∨ j=b→∃ u,I u=j.succ) ∧ PositivePairCancellation (X a) (X b)) ∨
    ∃ a : Fin z,(∃ j,I j=0) ∧ (∃ j,I j=a.succ) ∧ PositivePairCancellation (X a) G := by
  intro D cz
  have types j : I j=0 ∨ ∃ a : Fin z,I j=a.succ :=
    Fin.cases (motive:=fun j=>j=0 ∨ ∃ a : Fin z,j=a.succ) (Or.inl rfl) (fun a=>Or.inr ⟨a,rfl⟩) (I j)
  have ne : (0:Fin 2)≠1 := by decide
  rcases types 0 with h0|⟨a,ha⟩ <;> rcases types 1 with h1|⟨b,hb⟩
  · exact (ne (Ii (h0.trans h1.symm))).elim
  · refine Or.inr ⟨b,⟨0,h0⟩,⟨1,hb⟩,?_⟩
    have p := positive_pair_from_two_rows D I c cp cz 1 0 (Ne.symm ne)
    rwa [h0,hb] at p
  · refine Or.inr ⟨a,⟨1,h1⟩,⟨0,ha⟩,?_⟩
    have p := positive_pair_from_two_rows D I c cp cz 0 1 ne
    rwa [ha,h1] at p
  · refine Or.inl ⟨a,b,fun eq=>ne (Ii (ha.trans ((congrArg Fin.succ eq).trans hb.symm))),?_,?_⟩
    · rintro _ (eq|eq)
      · subst_vars;exact ⟨0,ha⟩
      · subst_vars;exact ⟨1,hb⟩
    · have p := positive_pair_from_two_rows D I c cp cz 0 1 ne
      rwa [ha,hb] at p

set_option maxHeartbeats 14000000 in
theorem one_guard_positive_triple_support {d z : Nat} (G : Fin d→R) (X : Fin z→Fin d→R)
    (I : Fin 3→Fin (z+1)) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ i,0<c i)
    (l : Fin 3) (hit : I l=0) :
    let D : Fin (z+1)→Fin d→R := Fin.cases G X
    coordinates (fun i=>D (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>D (I (omitFamilyIndex i j)))) →
    ∃ a b,a≠b ∧ (∃ j,I j=a.succ) ∧ (∃ j,I j=b.succ) ∧
      PositiveTripleCancellation (X a) (X b) G ∧
      CoordinateIndependent (Fin.cases (X b) (fun _ : Fin 1=>G)) := by
  intro D cz basis
  let u := omitFamilyIndex l
  have ui : Function.Injective u := omitFamilyIndex_inj l
  have un a : u a≠l := omitFamilyIndex_not l a
  have mac a : ∃ b : Fin z,I (u a)=b.succ := by
    have out := Fin.cases (motive:=fun j=>j=0 ∨ ∃ a,j=a.succ) (Or.inl rfl) (fun a=>Or.inr ⟨a,rfl⟩) (I (u a))
    exact out.resolve_left (fun e=>un a (Ii (e.trans hit.symm)))
  obtain ⟨a,ha⟩ := mac 0
  obtain ⟨b,hb⟩ := mac 1
  let J : Fin 3→Fin 3 := Fin.cases (u 0) (Fin.cases (u 1) (fun _ : Fin 1=>l))
  have ab : u 0≠u 1 := fun e=>(by decide : (0:Fin 2)≠1) (ui e)
  have Ji : Function.Injective J := by
    intro i j e
    rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl
    all_goals first | rfl | exact (ab e).elim | exact (ab e.symm).elim |
      exact (un 0 e).elim | exact (un 0 e.symm).elim | exact (un 1 e).elim | exact (un 1 e.symm).elim
  have r0 : D (I (J 0))=X a := by change D (I (u 0))=X a;rw [ha];rfl
  have r1 : D (I (J 1))=X b := by change D (I (u 1))=X b;rw [hb];rfl
  have r2 : D (I (J 2))=G := by change D (I l)=G;rw [hit];rfl
  obtain ⟨C,Cp,Cz,CI⟩ := positive_circuit_reindex (fun i=>D (I i)) c cp cz basis J Ji
  refine ⟨a,b,fun e=>ab (Ii (ha.trans ((congrArg Fin.succ e).trans hb.symm))),⟨u 0,ha⟩,⟨u 1,hb⟩,?_,?_⟩
  · refine ⟨C 0,C 1,C 2,Cp 0,Cp 1,Cp 2,fun k=>?_⟩
    have h := congrFun Cz k
    change finSum (fun a=>C a*D (I (J a)) k)=0 at h
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
    change C 0*D (I (J 0)) k+(C 1*D (I (J 1)) k+C 2*D (I (J 2)) k)=0 at h
    rw [r0,r1,r2] at h
    grind only
  · have eq : (fun j : Fin 2=>D (I (J j.succ)))=Fin.cases (X b) (fun _ : Fin 1=>G) := by
      funext j
      exact Fin.cases (motive:=fun j=>D (I (J j.succ))=
        Fin.cases (motive:=fun _=>Fin d→R) (X b) (fun _ : Fin 1=>G) j) r1
        (fun a=>by rw [Subsingleton.elim a (0:Fin 1)];exact r2) j
    exact eq ▸ CI

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
