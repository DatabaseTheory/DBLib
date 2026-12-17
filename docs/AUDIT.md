# Audit Order

Bottom-up reading order for a manual full-file audit of the current `DBLib/` modules,
following the import graph. Checked entries record owner approval; unchecked
entries await review.
Revisit affected entries when their interfaces or implementations change.

## Core

- [x] [Core/Basic.lean](../DBLib/Core/Basic.lean)
- [x] [Core/Variables.lean](../DBLib/Core/Variables.lean)
- [x] [Core/Assignment.lean](../DBLib/Core/Assignment.lean)
- [x] [Core/Interpretation.lean](../DBLib/Core/Interpretation.lean)
- [x] [Core/Enumeration.lean](../DBLib/Core/Enumeration.lean)
- [x] [Core/FreshNames.lean](../DBLib/Core/FreshNames.lean)
- [x] [Core/Heading.lean](../DBLib/Core/Heading.lean)
- [x] [Core/Tuple.lean](../DBLib/Core/Tuple.lean)
- [x] [Core/AssignmentsAndTuples.lean](../DBLib/Core/AssignmentsAndTuples.lean)
- [x] [Core/FinRelation.lean](../DBLib/Core/FinRelation.lean)
- [x] [Core/Schema.lean](../DBLib/Core/Schema.lean)
- [x] [Core/Instance.lean](../DBLib/Core/Instance.lean)
- [x] [Core/Query.lean](../DBLib/Core/Query.lean)

## RelAlg

- [x] [RelAlg/Syntax.lean](../DBLib/RelAlg/Syntax.lean)
- [x] [RelAlg/Semantics.lean](../DBLib/RelAlg/Semantics.lean)
- [x] [RelAlg/Properties.lean](../DBLib/RelAlg/Properties.lean)
- [x] [RelAlg/ActiveDomain.lean](../DBLib/RelAlg/ActiveDomain.lean)

## RelCalc

- [x] [RelCalc/Syntax.lean](../DBLib/RelCalc/Syntax.lean)
- [x] [RelCalc/Satisfaction.lean](../DBLib/RelCalc/Satisfaction.lean)
- [x] [RelCalc/Renaming.lean](../DBLib/RelCalc/Renaming.lean)
- [x] [RelCalc/Quantifiers.lean](../DBLib/RelCalc/Quantifiers.lean)
- [x] [RelCalc/AdomSemantics.lean](../DBLib/RelCalc/AdomSemantics.lean)

## Equivalence and Translations

Language-neutral denotations depend only on Core and precede both directional compilers.
Codd's theorem combines their existence results at a fixed heading.

- [x] [RelAlg/ToRelCalc.lean](../DBLib/RelAlg/ToRelCalc.lean)
- [x] [RelCalc/ToRelAlg.lean](../DBLib/RelCalc/ToRelAlg.lean)
- [x] [Equiv/Codd.lean](../DBLib/Equiv/Codd.lean)

## Polymatroids

The polymatroid theory does not depend on databases.

- [ ] [Polymatroid/Basic.lean](../DBLib/Polymatroid/Basic.lean)
- [ ] [Polymatroid/Instances.lean](../DBLib/Polymatroid/Instances.lean)
- [ ] [Polymatroid/Lattice.lean](../DBLib/Polymatroid/Lattice.lean)
- [ ] [Polymatroid/ShannonInequality.lean](../DBLib/Polymatroid/ShannonInequality.lean)
- [ ] [Polymatroid/Farkas.lean](../DBLib/Polymatroid/Farkas.lean)
- [ ] [Polymatroid/ShannonFlow.lean](../DBLib/Polymatroid/ShannonFlow.lean)
- [ ] [Polymatroid/RationalWitness.lean](../DBLib/Polymatroid/RationalWitness.lean)
- [ ] [Polymatroid/IntegralFlow.lean](../DBLib/Polymatroid/IntegralFlow.lean)
- [ ] [Polymatroid/ProofSequence.lean](../DBLib/Polymatroid/ProofSequence.lean)
- [ ] [Polymatroid/IdentityForm.lean](../DBLib/Polymatroid/IdentityForm.lean)
- [ ] [Polymatroid/ProofSequenceExistence.lean](../DBLib/Polymatroid/ProofSequenceExistence.lean)
- [ ] [Polymatroid/WeightedProofSequence.lean](../DBLib/Polymatroid/WeightedProofSequence.lean)
- [ ] [Polymatroid/IntegralSolution.lean](../DBLib/Polymatroid/IntegralSolution.lean)
- [ ] [Polymatroid/Route.lean](../DBLib/Polymatroid/Route.lean)
- [ ] [Polymatroid/RoutePass.lean](../DBLib/Polymatroid/RoutePass.lean)
- [ ] [Polymatroid/ShortProofSequence.lean](../DBLib/Polymatroid/ShortProofSequence.lean)
- [ ] [Polymatroid/HeavyTerm.lean](../DBLib/Polymatroid/HeavyTerm.lean)
- [ ] [Polymatroid/SourceSize.lean](../DBLib/Polymatroid/SourceSize.lean)
- [ ] [Polymatroid/WitnessSize.lean](../DBLib/Polymatroid/WitnessSize.lean)
- [ ] [Polymatroid/ScalingProofSequence.lean](../DBLib/Polymatroid/ScalingProofSequence.lean)
- [ ] [Polymatroid/GeneralProofSequence.lean](../DBLib/Polymatroid/GeneralProofSequence.lean)
- [ ] [Polymatroid/Reset.lean](../DBLib/Polymatroid/Reset.lean)
- [ ] [Polymatroid/Shearer.lean](../DBLib/Polymatroid/Shearer.lean)
