module

public import Mixing

/-! Every statement of the paper in both Lean translations, each closed by its proof, and the axioms the proofs rest on.
Run `lake env lean Final.lean` after `lake build`. The output has to be `logs/axioms.txt`. -/

@[expose] public section

namespace Final

-- the first translation (`Mixing/Statements.lean`)
theorem lemma_5_1 : Mixing.Lemma_5_1 := Mixing.lemma_5_1
theorem theorem_1_1 : Mixing.Theorem_1_1 := Mixing.theorem_1_1
theorem theorem_1_2 : Mixing.Theorem_1_2 := Mixing.theorem_1_2
theorem corollary_1_3 : Mixing.Corollary_1_3 := Mixing.corollary_1_3
theorem theorem_1_4 : Mixing.Theorem_1_4 := Mixing.theorem_1_4
theorem theorem_1_5 : Mixing.Theorem_1_5 := Mixing.theorem_1_5
theorem theorem_1_6 : Mixing.Theorem_1_6 := Mixing.theorem_1_6
theorem two_states : Mixing.TwoStateFormula := Mixing.two_state_formula
theorem equality_two : Mixing.EqualityTwo := Mixing.equality_two
theorem theorem_1_7 : Mixing.Theorem_1_7 := Mixing.theorem_1_7
theorem corollary_1_8 : Mixing.Corollary_1_8 := Mixing.corollary_1_8
theorem proposition_7_1 : Mixing.Proposition_7_1 := Mixing.proposition_7_1
theorem kemeny_identity : Mixing.KemenyIdentity := Mixing.kemeny_identity
theorem erlang_formula : Mixing.ErlangFormula := Mixing.erlang_formula
theorem gamma_spec : Mixing.GammaSpec := Mixing.gamma_spec
theorem process_law : Mixing.Semigroup_process_law := Mixing.semigroup_process_law

-- the second translation (`Mixing/SecondReading.lean`), through the comparisons in `Mixing/Agree.lean`
theorem second_5_1 : SecondReading.Lemma_5_1 := Mixing.agree_5_1 lemma_5_1
theorem second_1_1 : SecondReading.Theorem_1_1 := Mixing.agree_1_1 theorem_1_1
theorem second_1_2 : SecondReading.Theorem_1_2 := Mixing.agree_1_2 theorem_1_2
theorem second_1_3 : SecondReading.Corollary_1_3 := Mixing.agree_1_3 corollary_1_3
theorem second_1_4 : SecondReading.Theorem_1_4 := Mixing.agree_1_4 theorem_1_4
theorem second_1_5 : SecondReading.Theorem_1_5 := Mixing.agree_1_5 theorem_1_5
theorem second_1_6 : SecondReading.Theorem_1_6 := Mixing.agree_1_6 theorem_1_6
theorem second_two : SecondReading.Two_state_formulas := Mixing.agree_two two_states
theorem second_equality : SecondReading.Equality_two_states := Mixing.agree_equality equality_two
theorem second_1_7 : SecondReading.Theorem_1_7 := Mixing.agree_1_7 theorem_1_7
theorem second_1_8 : SecondReading.Corollary_1_8 := Mixing.agree_1_8 corollary_1_8
theorem second_7_1 : SecondReading.Proposition_7_1 := Mixing.agree_7_1 proposition_7_1
theorem second_process : SecondReading.Semigroup_process_law := Mixing.semigroup_process_second

end Final

-- the lemmas of Section 2 that the paper states by number
#check @MicchelliWilloughby.micchelli_willoughby
#check @Mixing.AHT.abbe_huang_telatar
#check @Mixing.AHT.lemma_2_4
#check @Mixing.AHT.mixed_bound
#check @Mixing.AHT.S_increase
#check @Mixing.AHT.S_decrease
#check @Mixing.sep_lower_path
#check @Mixing.sep_upper_all

#print axioms Final.lemma_5_1
#print axioms Final.theorem_1_1
#print axioms Final.theorem_1_2
#print axioms Final.corollary_1_3
#print axioms Final.theorem_1_4
#print axioms Final.theorem_1_5
#print axioms Final.theorem_1_6
#print axioms Final.two_states
#print axioms Final.equality_two
#print axioms Final.theorem_1_7
#print axioms Final.corollary_1_8
#print axioms Final.proposition_7_1
#print axioms Final.kemeny_identity
#print axioms Final.erlang_formula
#print axioms Final.gamma_spec
#print axioms Final.process_law
#print axioms Final.second_5_1
#print axioms Final.second_1_1
#print axioms Final.second_1_2
#print axioms Final.second_1_3
#print axioms Final.second_1_4
#print axioms Final.second_1_5
#print axioms Final.second_1_6
#print axioms Final.second_two
#print axioms Final.second_equality
#print axioms Final.second_1_7
#print axioms Final.second_1_8
#print axioms Final.second_7_1
#print axioms Final.second_process
#print axioms MicchelliWilloughby.micchelli_willoughby
#print axioms Mixing.AHT.abbe_huang_telatar
#print axioms Mixing.AHT.lemma_2_4
#print axioms Mixing.AHT.mixed_bound
#print axioms Mixing.AHT.S_increase
#print axioms Mixing.AHT.S_decrease
#print axioms Mixing.sep_lower_path
