import AWGNTwoPolarSupportsFiveSixResidual
import AWGNOppositeActualClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

theorem orthogonal_negative_guard_span_eq_zero {b d : Nat} (D : Fin b→Fin d→R)
    (c : Fin b→R) (x : Fin d→R) (e : x=(fun j=> -(coordinates D c j)))
    (p : ∀ u,dot (D u) x=0) : x=(fun _=>0) := by
  have z : dot x x=0 := by
    have e0 : dot (fun j=> -(coordinates D c j)) x=0 := by
      rw [negative_frame_dot_eq_sumSixResidual]
      have term : (fun u=>c u*(-dot (D u) x))=(fun _=>0) := by
        funext u
        rw [p u]
        grind only
      rw [term,AwgnFieldProjection.finSum_zero]
    exact (congrArg (fun u=>dot u x) e).trans e0
  exact funext (AwgnFieldProjection.dot_self_eq_zero x z)

theorem full_guard_coefficient_recast {b d : Nat} (hb : b=2) (D : Fin b→Fin d→R) (c : Fin 2→R) :
    coordinates (fun i=>D (Fin.cast hb.symm i)) c =
      coordinates D (fun i=>c (Fin.cast hb i)) := by
  funext j
  change finSum (fun i=>c i*D (Fin.cast hb.symm i) j) =
    finSum (fun i=>c (Fin.cast hb i)*D i j)
  rw [←cast_fin_sum hb.symm (fun i=>c (Fin.cast hb i)*D i j)]
  congr 1

theorem two_guard_positive_support_full_or_one {d : Nat} (D : Fin 2→Fin d→R) (c : Fin 2→R)
    (cp : ∀ j,0≤c j) (has : ∃ j,0<c j)
    (sep : ∀ i j,c i=0→0<c j→dot (D i) (D j)=0) :
    (∀ j,0<c j) ∨ ∃ i j,i≠j ∧ 0<c i ∧ c j=0 ∧ dot (D i) (D j)=0 ∧
      (fun u=> -(coordinates D c u))=(fun u=> -(c i*D i u)) := by
  classical
  by_cases full : ∀ j,0<c j
  · exact Or.inl full
  · obtain ⟨i,ip⟩ := has
    have ex : ∃ j,¬0<c j := by
      apply Classical.byContradiction
      exact fun no=>full (fun j=>Classical.byContradiction (fun np=>no ⟨j,np⟩))
    obtain ⟨j,jN⟩ := ex
    have z : c j=0 := by have p := cp j;grind only
    have ne : i≠j := fun e=>jN (e ▸ ip)
    have orth : dot (D i) (D j)=0 := (AwgnFieldProjection.dot_comm _ _).trans (sep j i z ip)
    apply Or.inr
    refine ⟨i,j,ne,ip,z,orth,?_⟩
    have brute : ∀ u : Fin 2,u=0 ∨ u=1 := by decide
    funext u
    have rel : coordinates D c u=c 0*D 0 u+c 1*D 1 u := by
      change finSum (fun v=>c v*D v u)=_
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    rw [rel]
    rcases brute i with rfl|rfl <;> rcases brute j with rfl|rfl
    · exact (ne rfl).elim
    · rw [z,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero]
    · rw [z,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
    · exact (ne rfl).elim

theorem disjoint_two_guard_supports_choose_singletons {d : Nat} (D : Fin 2→Fin d→R)
    (c e : Fin 2→R) (c0 : ∀ i,0≤c i) (e0 : ∀ i,0≤e i)
    (cp : ∃ i,0<c i) (ep : ∃ i,0<e i) (dis : ∀ i,0<c i→e i=0)
    (dot01 : dot (D 0) (D 1)=0) :
    ∃ i j,i≠j ∧ dot (D i) (D j)=0 ∧ 0<c i ∧ 0<e j ∧ c j=0 ∧ e i=0 ∧
      (fun u=> -(coordinates D c u))=(fun u=> -(c i*D i u)) ∧
      (fun u=> -(coordinates D e u))=(fun u=> -(e j*D j u)) := by
  obtain ⟨i,ip⟩ := cp
  obtain ⟨j,jp⟩ := ep
  have ei := dis i ip
  have ne : i≠j := by intro x;subst j;grind only
  have cj : c j=0 := by
    have C := c0 j
    by_cases p : 0<c j
    · have E := dis j p
      grind only
    · grind only
  have brute : ∀ u : Fin 2,u=0 ∨ u=1 := by decide
  have orth : dot (D i) (D j)=0 := by
    rcases brute i with rfl|rfl <;> rcases brute j with rfl|rfl
    · exact (ne rfl).elim
    · exact dot01
    · exact (AwgnFieldProjection.dot_comm _ _).trans dot01
    · exact (ne rfl).elim
  have sep a b (ha : a≠b) : dot (D a) (D b)=0 := by
    rcases brute a with rfl|rfl <;> rcases brute b with rfl|rfl
    · exact (ha rfl).elim
    · exact dot01
    · exact (AwgnFieldProjection.dot_comm _ _).trans dot01
    · exact (ha rfl).elim
  have C := two_guard_positive_support_full_or_one D c c0 ⟨i,ip⟩
    (fun a b z p=>sep a b (fun eq=>by subst b;grind only))
  have E := two_guard_positive_support_full_or_one D e e0 ⟨j,jp⟩
    (fun a b z p=>sep a b (fun eq=>by subst b;grind only))
  have cR : (fun u=> -(coordinates D c u))=(fun u=> -(c i*D i u)) := by
    rcases C with full|⟨a,b,ab,ap,bz,_,r⟩
    · have z:=full j;grind only
    · have ai : a=i := by
        rcases brute a with rfl|rfl <;> rcases brute i with rfl|rfl <;>
          rcases brute b with rfl|rfl <;> first | rfl | exact (ab rfl).elim | grind only
      rwa [ai] at r
  have eR : (fun u=> -(coordinates D e u))=(fun u=> -(e j*D j u)) := by
    rcases E with full|⟨a,b,ab,ap,bz,_,r⟩
    · have z:=full i;grind only
    · have aj : a=j := by
        rcases brute a with rfl|rfl <;> rcases brute j with rfl|rfl <;>
          rcases brute b with rfl|rfl <;> first | rfl | exact (ab rfl).elim | grind only
      rwa [aj] at r
  exact ⟨i,j,ne,orth,ip,jp,cj,ei,cR,eR⟩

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
