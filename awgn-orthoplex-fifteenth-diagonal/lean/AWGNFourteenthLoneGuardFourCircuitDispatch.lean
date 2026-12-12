import AWGNFourteenthLoneGuardFourCircuitTerminal
import AWGNFourteenthThreeTailRankExact
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors finSum)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_lone_guard_four_circuit_from_support {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hb : B.b=1) (count : base.length=h+f) (hh : h=7)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    {z : Nat} (E : Fin z→Fin B.q) (Ei : Function.Injective E) (Ez : ∀ i,(P.cov (E i)).pk.weight=0)
    (I : Fin 4→Fin (B.b+z)) (Ii : Function.Injective I) (c : Fin 4→R) (cp : ∀ i,0<c i)
    (d : Fin B.b) (l : Fin 4) (lg : I l=Fin.castAdd z d)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yL : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
    coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>V (I (omitFamilyIndex i j)))) →
    OneMacroTerminalSevenResidual base Z B.F f := by
  classical
  intro V cz bas
  let u := omitFamilyIndex l
  have ui : Function.Injective u := omitFamilyIndex_inj l
  have un a : u a≠l := omitFamilyIndex_not l a
  have mc a : ∃ b,I (u a)=Fin.natAdd B.b b := by
    have test (q : Fin (B.b+z)) : I (u a)=q→∃ b,I (u a)=Fin.natAdd B.b b := by
      refine Fin.addCases (motive:=fun q=>I (u a)=q→∃ b,I (u a)=Fin.natAdd B.b b) ?_ ?_ q
      · intro d' eq
        have ed : d'=d := Fin.ext (by have a:=d'.isLt;have b:=d.isLt;omega)
        exact (un a (Ii (eq.trans ((congrArg (Fin.castAdd z) ed).trans lg.symm)))).elim
      · exact fun j eq=>⟨j,eq⟩
    exact test _ rfl
  let J := fun a=>Classical.choose (mc a)
  have Jm a : I (u a)=Fin.natAdd B.b (J a) := Classical.choose_spec (mc a)
  have Ji : Function.Injective J := fun a b e=>ui (Ii ((Jm a).trans ((congrArg (Fin.natAdd B.b) e).trans (Jm b).symm)))
  let N := fun a=>E (J a)
  have Ni : Function.Injective N := fun a b e=>Ji (Ei e)
  let perm := Fin.addCases (motive:=fun _=>Fin 4) u (fun _ : Fin 1=>l)
  have permI : Function.Injective perm := fin_join_injective_disjoint u (fun _ : Fin 1=>l) ui
    (fun _ _ _=>Subsingleton.elim _ _) (fun i _=>un i)
  obtain ⟨c',cp',cz',base'⟩ := positive_circuit_reindex (fun i=>V (I i)) c cp cz bas perm permI
  let VV := Fin.cases (motive:=fun _=>Fin (n+7)→R) (P.cov (N 0)).pk.val
      (Fin.cases (P.cov (N 1)).pk.val (Fin.cases (P.cov (N 2)).pk.val (fun _ : Fin 1=>v (B.D d))))
  have row (a : Fin 4) : V (I (perm a))=VV a := by
    refine Fin.addCases (motive:=fun a=>V (I (perm a))=VV a) ?_ ?_ a
    · intro a
      simp only [perm,Fin.addCases_left,Jm,V,joinVectors,Fin.addCases_right]
      have cases : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2 := by decide
      rcases cases a with rfl|rfl|rfl <;> rfl
    · intro a
      rw [Subsingleton.elim a (0:Fin 1)]
      simp only [perm,Fin.addCases_right,lg,V,joinVectors,Fin.addCases_left]
      rfl
  have eqV : (fun i=>V (I (perm i)))=VV := funext row
  have cz0 : coordinates VV c'=(fun _=>0) := eqV ▸ cz'
  have eqU : (fun a : Fin 3=>V (I (perm a.succ)))=
      Fin.cases (P.cov (N 1)).pk.val (Fin.cases (P.cov (N 2)).pk.val (fun _ : Fin 1=>v (B.D d))) := by
    funext a
    rw [row]
    rfl
  have ind : CoordinateIndependent (Fin.cases (P.cov (N 1)).pk.val
      (Fin.cases (P.cov (N 2)).pk.val (fun _ : Fin 1=>v (B.D d)))) := eqU ▸ base'
  have rk := B.three_tail_rank_upper count (N 0) (N 1) (N 2)
    (fun e=>(by decide : (0:Fin 3)≠1) (Ni e))
    (fun e=>(by decide : (0:Fin 3)≠2) (Ni e))
    (fun e=>(by decide : (1:Fin 3)≠2) (Ni e))
  have rk' : (B.k (N 0)+B.k (N 1))+B.k (N 2)=3 := by
    have P0:=B.kpos (N 0);have P1:=B.kpos (N 1);have P2:=B.kpos (N 2)
    omega
  exact B.rank_three_lone_guard_four_circuit_terminal P N Ni (fun i=>Ez (J i)) d c' cp' cz0 ind rk' K0 sp y yL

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
