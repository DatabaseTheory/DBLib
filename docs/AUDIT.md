# Audit Order

Bottom-up reading order for a manual full-file audit of the current `Theory/` modules,
following the import graph. All entries record owner approval of the current Theory snapshot.
Revisit affected entries when their interfaces or implementations change.

## Core

- [x] [Core/Basic.lean](../Theory/Core/Basic.lean)
- [x] [Core/Variables.lean](../Theory/Core/Variables.lean)
- [x] [Core/Assignment.lean](../Theory/Core/Assignment.lean)
- [x] [Core/Interpretation.lean](../Theory/Core/Interpretation.lean)
- [x] [Core/Enumeration.lean](../Theory/Core/Enumeration.lean)
- [x] [Core/FreshNames.lean](../Theory/Core/FreshNames.lean)
- [x] [Core/Heading.lean](../Theory/Core/Heading.lean)
- [x] [Core/Tuple.lean](../Theory/Core/Tuple.lean)
- [x] [Core/AssignmentsAndTuples.lean](../Theory/Core/AssignmentsAndTuples.lean)
- [x] [Core/FinRelation.lean](../Theory/Core/FinRelation.lean)
- [x] [Core/Schema.lean](../Theory/Core/Schema.lean)
- [x] [Core/Instance.lean](../Theory/Core/Instance.lean)
- [x] [Core/Query.lean](../Theory/Core/Query.lean)

## RelAlg

- [x] [RelAlg/Syntax.lean](../Theory/RelAlg/Syntax.lean)
- [x] [RelAlg/Semantics.lean](../Theory/RelAlg/Semantics.lean)
- [x] [RelAlg/Properties.lean](../Theory/RelAlg/Properties.lean)
- [x] [RelAlg/ActiveDomain.lean](../Theory/RelAlg/ActiveDomain.lean)

## RelCalc

- [x] [RelCalc/Syntax.lean](../Theory/RelCalc/Syntax.lean)
- [x] [RelCalc/Satisfaction.lean](../Theory/RelCalc/Satisfaction.lean)
- [x] [RelCalc/Renaming.lean](../Theory/RelCalc/Renaming.lean)
- [x] [RelCalc/Quantifiers.lean](../Theory/RelCalc/Quantifiers.lean)
- [x] [RelCalc/AdomSemantics.lean](../Theory/RelCalc/AdomSemantics.lean)

## Equivalence and Translations

Language-neutral denotations depend only on Core and precede both directional compilers.
Codd's theorem combines their existence results at a fixed heading.

- [x] [RelAlg/ToRelCalc.lean](../Theory/RelAlg/ToRelCalc.lean)
- [x] [RelCalc/ToRelAlg.lean](../Theory/RelCalc/ToRelAlg.lean)
- [x] [Equiv/Codd.lean](../Theory/Equiv/Codd.lean)
