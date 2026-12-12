import SelfFibres
import ExceptionalOrbit

namespace A238822Even.ResidueLift
open FiniteRelations

def lowExceptional : List Triple :=
  permutations 5 6 12 ++ permutations 10 9 3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem low_exceptional_check :
    ∀ (a b c : Fin 15), let S := pairTriple 30 0 a.val b.val c.val
      (bagSame 30 S ex0=true ∨ bagSame 30 S ex15=true) →
        (a.val,b.val,c.val) ∈ lowExceptional := by
  decide +kernel

theorem exceptional_form {n a b c : Nat} (n0 : 0<n) (nEven : n%2=0)
    (aB : a<3*n) (bB : b<3*n) (cB : c<3*n)
    (h : ExceptionalFibre (n/n.gcd 5) (n.gcd 5) a b c) :
    ∃ k, n=10*k ∧ (a,b,c)∈exceptionalRadii k := by
  let d := n.gcd 5
  let q := n/d
  change ExceptionalFibre q d a b c at h
  obtain ⟨d5,aMod,bMod,cMod,cert⟩ := h
  have qd : q*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n 5)
  have q5 : q*5=n := d5 ▸ qd
  have q0 : 0<q := by omega
  let k := q/2
  have q2 : q=2*k := by dsimp [k]; omega
  have m : 15*q=3*n := by omega
  have jA : a/q<15 := (Nat.div_lt_iff_lt_mul q0).mpr (m.symm ▸ aB)
  have jB : b/q<15 := (Nat.div_lt_iff_lt_mul q0).mpr (m.symm ▸ bB)
  have jC : c/q<15 := (Nat.div_lt_iff_lt_mul q0).mpr (m.symm ▸ cB)
  have L := low_exceptional_check ⟨a/q,jA⟩ ⟨b/q,jB⟩ ⟨c/q,jC⟩ cert
  let scale : Triple → Triple := fun s => (s.1*q,s.2.1*q,s.2.2*q)
  have H : scale (a/q,b/q,c/q)∈lowExceptional.map scale :=
    List.mem_map.mpr ⟨(a/q,b/q,c/q),L,rfl⟩
  have out : lowExceptional.map scale=exceptionalRadii k := by
    simp [scale,lowExceptional,permutations,exceptionalRadii,q2,← Nat.mul_assoc]
  rw [out] at H
  have eA : a/q*q=a := by
    have e := Nat.mod_add_div a q
    rw [aMod,Nat.zero_add,Nat.mul_comm] at e
    exact e
  have eB : b/q*q=b := by
    have e := Nat.mod_add_div b q
    rw [bMod,Nat.zero_add,Nat.mul_comm] at e
    exact e
  have eC : c/q*q=c := by
    have e := Nat.mod_add_div c q
    rw [cMod,Nat.zero_add,Nat.mul_comm] at e
    exact e
  refine ⟨k,by omega,?_⟩
  simpa only [scale,eA,eB,eC] using H

end A238822Even.ResidueLift

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
