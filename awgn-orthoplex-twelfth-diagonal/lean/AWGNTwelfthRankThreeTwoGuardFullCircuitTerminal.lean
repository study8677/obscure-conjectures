import AWGNTwelfthRankThreeGuardedActiveCircuit
import AWGNFinitePositiveCircuitReindex
import AWGNTwelfthRankThreeTwoGuardsFourPositiveTerminal
import AWGNFourCoefficientSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates joinVectors CoordinateIndependent finSum)

private theorem fin_four_complete : ∀ a : Fin 4,a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by decide

set_option maxHeartbeats 14000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_two_guard_full_circuit_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hb : B.b=2) (hq : B.q=3)
    (rk : ∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=3)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    {z : Nat} (E : Fin z→Fin B.q) (Ei : Function.Injective E) (Ez : ∀ i,(P.cov (E i)).pk.weight=0)
    (I : Fin 4→Fin (B.b+z)) (Ii : Function.Injective I) (Is : ∀ j,∃ i,I i=j) (c : Fin 4→R) (cp : ∀ i,0<c i)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (yz : ∀ k,y k=(fun _=>0))
    (zero : ∀ k,(∀ i j,I i=Fin.natAdd B.b j→E j≠k)→(P.cov k).pk.val=(fun _=>0)) :
    let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
    coordinates (fun i=>D (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>D (I (omitFamilyIndex i j)))) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro D cz baseI
  have zu := fin_injective_length_le I Ii
  have zl := fin_surjective_length_le I Is
  have zz : z=2 := by omega
  subst z
  let i := E 0
  let j := E 1
  have ij : i≠j := fun e=>(by decide : (0:Fin 2)≠1) (Ei e)
  let k₀ := 3-i.val-j.val
  have ne : i.val≠j.val := fun e=>ij (Fin.ext e)
  have ib := i.isLt
  have jb := j.isLt
  let k : Fin B.q := ⟨k₀,by dsimp [k₀];omega⟩
  have ki : k≠i := by
    intro e
    have h : k₀=i.val := congrArg Fin.val e
    dsimp [k₀] at h
    omega
  have kj : k≠j := by
    intro e
    have h : k₀=j.val := congrArg Fin.val e
    dsimp [k₀] at h
    omega
  have kv : (P.cov k).pk.val=(fun _=>0) := by
    apply zero k
    intro _ t _
    have cases : ∀ t : Fin 2,t=0 ∨ t=1 := by decide
    rcases cases t with rfl|rfl
    · exact Ne.symm ki
    · exact Ne.symm kj
  have kp : 0<(P.cov k).pk.weight := by
    have z := (P.cov k).pk.weight0
    apply Classical.byContradiction
    intro bad
    have wz : (P.cov k).pk.weight=0 := by grind only
    obtain ⟨a,ne⟩ := physical_covering_val_nonzero_of_weight_zero (P.cov k).pk wz
    exact ne (congrFun kv a)
  let d : Fin B.b := Fin.cast hb.symm (0:Fin 2)
  let e : Fin B.b := Fin.cast hb.symm (1:Fin 2)
  have de : d≠e := fun h=>(by decide : (0:Nat)≠1) (congrArg (fun a : Fin B.b=>a.val) h)
  let J : Fin 4→Fin (B.b+2) := Fin.cases (Fin.natAdd B.b (0:Fin 2))
    (Fin.cases (Fin.natAdd B.b (1:Fin 2)) (Fin.cases (Fin.castAdd 2 d) (fun _=>Fin.castAdd 2 e)))
  have jv (l : Fin 4) : (J l).val=(if l=0 then B.b else if l=1 then B.b+1 else if l=2 then 0 else 1) := by
    rcases fin_four_complete l with rfl|rfl|rfl|rfl <;> simp only [J] <;> rfl
  have Ji : Function.Injective J := by
    intro a b eq
    have e := congrArg (fun j : Fin (B.b+2)=>j.val) eq
    rw [jv,jv] at e
    rcases fin_four_complete a with rfl|rfl|rfl|rfl <;> rcases fin_four_complete b with rfl|rfl|rfl|rfl
    all_goals first | rfl | (simp only [show (0:Fin 4)≠1 by decide,show (1:Fin 4)≠0 by decide,
      show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,
      show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,ite_true,ite_false] at e; omega)
  let L := fun a=>Classical.choose (Is (J a))
  have eL a : I (L a)=J a := Classical.choose_spec (Is (J a))
  have Li : Function.Injective L := fun a b eq=>Ji ((eL a).symm.trans ((congrArg I eq).trans (eL b)))
  let V := fun a=>D (I a)
  obtain ⟨coef,spos,sz,sind⟩ := positive_circuit_reindex V c cp cz baseI L Li
  have ej a : V (L a)=D (J a) := congrArg D (eL a)
  have E4 : (fun a=>V (L a))=Fin.cases (P.cov i).pk.val
    (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) (fun _ : Fin 1=>v (B.D e)))) := by
    funext a
    rw [ej]
    rcases fin_four_complete a with rfl|rfl|rfl|rfl
    · change D (Fin.natAdd B.b (0:Fin 2))=_
      simp only [D,joinVectors,Fin.addCases_right,i]
      rfl
    · change D (Fin.natAdd B.b (1:Fin 2))=_
      simp only [D,joinVectors,Fin.addCases_right,j]
      rfl
    · change D (Fin.castAdd 2 d)=_
      simp only [D,joinVectors,Fin.addCases_left]
      rfl
    · change D (Fin.castAdd 2 e)=_
      simp only [D,joinVectors,Fin.addCases_left]
      rfl
  rw [E4] at sz
  have I3 : CoordinateIndependent (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) (fun _ : Fin 1=>v (B.D e)))) := by
    have G : (fun a : Fin 3=>V (L a.succ))=
      Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) (fun _ : Fin 1=>v (B.D e))) := by
      funext a
      exact congrFun E4 a.succ
    rwa [G] at sind
  let r := coef 1/coef 0
  let u := coef 2/coef 0
  let w := coef 3/coef 0
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ (spos 1) (spos 0)).2.2.2
  have up : 0<u := (dual_positive_quantities_nonzero _ _ (spos 2) (spos 0)).2.2.2
  have wp : 0<w := (dual_positive_quantities_nonzero _ _ (spos 3) (spos 0)).2.2.2
  have rel t : (P.cov i).pk.val t+r*(P.cov j).pk.val t+u*v (B.D d) t+w*v (B.D e) t=0 := by
    have Z := congrFun sz t
    let W : Fin 4→Fin (n+6)→R := Fin.cases (P.cov i).pk.val
      (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) (fun _ : Fin 1=>v (B.D e))))
    change finSum (fun a : Fin 4=>coef a*W a t)=0 at Z
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at Z
    change coef 0*(P.cov i).pk.val t+(coef 1*(P.cov j).pk.val t+(coef 2*v (B.D d) t+coef 3*v (B.D e) t))=0 at Z
    exact awgn_normalize_quad _ _ _ _ _ _ _ _ (spos 0) (by grind only)
  exact B.rank_three_two_guards_four_positive_terminal P i j k ij (Ne.symm ki) (Ne.symm kj)
    (rk i j k ij (Ne.symm ki) (Ne.symm kj)) d e de (Ez 0) (Ez 1) r u w rp up wp rel I3 K0 sp y yl kp kv yz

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
