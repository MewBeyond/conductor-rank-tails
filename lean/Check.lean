import Conventions

/-! Public input definitions, selected signatures and every named proof dependency list. -/

#print Tails.expect
#print Tails.Factors
#print Tails.Independent
#print Tails.Conductor
#print Tails.EllipticRHExplicitBound
#print Tails.JOPHeightTail
#print Tails.Covers
#print Tails.JOPLocalDensity
#print Tails.DensitySum
#print Tails.WeakBSD
#print Tails.Count
#print Tails.Standard.Formula
#print Tails.Standard.primitive
#print Tails.Standard.H
#print Tails.Standard.lambda
#print Tails.Standard.primeSum
#print Tails.Standard.tailBound
#print Tails.Standard.momentBound
#print Tails.Standard.classes
#print Tails.Standard.high

#check Tails.traceSquare
#check Tails.sumTrace
#check Tails.singularTrace
#check Tails.rowBound
#check Tails.rowZero
#check Tails.crtIndependent
#check Tails.weightMajor
#check Tails.weightMass
#check Tails.massBound
#check Tails.reproduce
#check Tails.transfer
#check Tails.weightedMoment
#check Tails.moment
#check Tails.omitted
#check Tails.variance
#check Tails.shortMoment
#check Tails.shortInterval
#check Tails.progression
#check Tails.mestre
#check Tails.heightTail
#check Tails.heightMoment
#check Tails.stripWidth
#check Tails.budget
#check Tails.periodCost
#check Tails.dyadicHeight
#check Tails.endpoints
#check Tails.dyadicConductor
#check Tails.absorb
#check Tails.conductorMixed
#check Tails.conductorTail
#check Tails.conductorMoment
#check Tails.partialSummation
#check Tails.algebraicHeight
#check Tails.algebraicConductor
#check Tails.Standard.legendre_period
#check Tails.Standard.fejer_kernel
#check Tails.Standard.formula_iff
#check Tails.Standard.local_iff
#check Tails.Standard.exceptional_iff
#check Tails.Standard.by_height
#check Tails.Standard.by_conductor

-- Tails.Height
#print axioms Tails.Poly.valid_of_coprime
#print axioms Tails.Poly.takeMax
#print axioms Tails.Poly.factorPrimitive
#print axioms Tails.Poly.cross
#print axioms Tails.Poly.factorHeight

-- Tails.Kummer
#print axioms Tails.Poly.Adj.symm
#print axioms Tails.Poly.Adj.reduce
#print axioms Tails.Poly.cubic_ne_zero
#print axioms Tails.Poly.coeffValid
#print axioms Tails.Poly.degreeBounds

-- Tails.Descent
#print axioms Tails.Poly.splitQuadratic
#print axioms Tails.Poly.step
#print axioms Tails.Poly.heightInequality

-- Tails.Frobenius
#print axioms Tails.charNeTwo
#print axioms Tails.twoNeZero
#print axioms Tails.Poly.frobCubic
#print axioms Tails.Poly.denDegree
#print axioms Tails.Poly.denNe
#print axioms Tails.Poly.numHeight
#print axioms Tails.Poly.discriminantIdentity
#print axioms Tails.Poly.numProd
#print axioms Tails.Poly.numAdj
#print axioms Tails.Poly.numEval

-- Tails.Roots
#print axioms Tails.Poly.multDegree
#print axioms Tails.Poly.multDvd
#print axioms Tails.Poly.startHeight

-- Tails.Trace
#print axioms Tails.primeGap
#print axioms Tails.integerBound
#print axioms Tails.traceSquare
#print axioms Tails.shiftedMean
#print axioms Tails.sumTrace
#print axioms Tails.repeatedRoot
#print axioms Tails.singularTrace

-- Tails.Rows
#print axioms Tails.rowZero
#print axioms Tails.rowBound
#print axioms Tails.lamEq
#print axioms Tails.lamBound
#print axioms Tails.lamPeriodic

-- Tails.Chebyshev
#print axioms Tails.logTwoLower
#print axioms Tails.logTwoUpper
#print axioms Tails.primeLeLog
#print axioms Tails.chebyshev
#print axioms Tails.logPrime
#print axioms Tails.halfRange

-- Tails.PrimeSums
#print axioms Tails.primeSums
#print axioms Tails.divisorSum

-- Tails.Score
#print axioms Tails.primeInfo
#print axioms Tails.coeffBound
#print axioms Tails.variance
#print axioms Tails.filterPrimes
#print axioms Tails.omitted

-- Tails.Period
#print axioms Tails.largerPeriod
#print axioms Tails.completeShift
#print axioms Tails.meanShift
#print axioms Tails.meanConst
#print axioms Tails.meanAdd
#print axioms Tails.meanScale
#print axioms Tails.meanMono
#print axioms Tails.meanNonneg
#print axioms Tails.meanSum

-- Tails.CRT
#print axioms Tails.modUnit
#print axioms Tails.shiftedRow
#print axioms Tails.splitAverage
#print axioms Tails.crtIndependent
#print axioms Tails.progressionZero

-- Tails.Phase
#print axioms Tails.phase_add
#print axioms Tails.phase_diff
#print axioms Tails.phase_zero
#print axioms Tails.phase_period
#print axioms Tails.phase_ne
#print axioms Tails.modeCancels

-- Tails.Weight
#print axioms Tails.modeBounds
#print axioms Tails.weightNonneg
#print axioms Tails.weightPeriodic
#print axioms Tails.phaseReal
#print axioms Tails.phaseMajor
#print axioms Tails.weightMajor
#print axioms Tails.massBound

-- Tails.Fejer
#print axioms Tails.weightExpand
#print axioms Tails.freqBound
#print axioms Tails.diagonal
#print axioms Tails.reproduce
#print axioms Tails.reproduceMean
#print axioms Tails.weightMass

-- Tails.Laplace
#print axioms Tails.expQuadratic
#print axioms Tails.expectConst
#print axioms Tails.expectAdd
#print axioms Tails.expectScale
#print axioms Tails.expectMono
#print axioms Tails.expectUniform
#print axioms Tails.oneLaplace
#print axioms Tails.laplace

-- Tails.Moment
#print axioms Tails.powerByExp
#print axioms Tails.balance
#print axioms Tails.momentConstantPos
#print axioms Tails.fromLaplace
#print axioms Tails.weightedMoment
#print axioms Tails.moment

-- Tails.Transfer
#print axioms Tails.matchesSum
#print axioms Tails.transferAux
#print axioms Tails.transfer

-- Tails.Short
#print axioms Tails.commonLength
#print axioms Tails.shortConstantPos
#print axioms Tails.shortMoment
#print axioms Tails.shortInterval

-- Tails.Models
#print axioms Tails.lowerX
#print axioms Tails.xPos
#print axioms Tails.expBound
#print axioms Tails.entropyNonneg
#print axioms Tails.formCast
#print axioms Tails.discCast
#print axioms Tails.discPos
#print axioms Tails.discHeight
#print axioms Tails.conductorPos
#print axioms Tails.conductorHeight
#print axioms Tails.discEq
#print axioms Tails.excessPos
#print axioms Tails.EllipticRHExplicitBound.cut

-- Tails.Detect
#print axioms Tails.largeNat
#print axioms Tails.largeLog
#print axioms Tails.largeEvent
#print axioms Tails.scaleLower
#print axioms Tails.scaleEq
#print axioms Tails.detectorError
#print axioms Tails.detect

-- Tails.Order
#print axioms Tails.stripFraction
#print axioms Tails.orderFits
#print axioms Tails.orderUpper
#print axioms Tails.orderFloor
#print axioms Tails.orderLower

-- Tails.Markov
#print axioms Tails.markOne
#print axioms Tails.markRatio
#print axioms Tails.markov

-- Tails.Rate
#print axioms Tails.saveSlack
#print axioms Tails.powerRate
#print axioms Tails.rateEventually
#print axioms Tails.stepRatePos
#print axioms Tails.stepSmall

-- Tails.Progression
#print axioms Tails.progression

-- Tails.Count
#print axioms Tails.Count.restrict
#print axioms Tails.Count.enlarge
#print axioms Tails.Count.none
#print axioms Tails.Count.split
#print axioms Tails.Count.fibers
#print axioms Tails.Count.constant
#print axioms Tails.Count.finite
#print axioms Tails.Count.ncard
#print axioms Tails.windowMem
#print axioms Tails.windowSize
#print axioms Tails.windowBound

-- Tails.Line
#print axioms Tails.capacityPos
#print axioms Tails.capacityLower
#print axioms Tails.capacityUpper
#print axioms Tails.indexExact
#print axioms Tails.indexBound
#print axioms Tails.countLine

-- Tails.Boxes
#print axioms Tails.sizeFactorPos
#print axioms Tails.ratePos
#print axioms Tails.rateMono
#print axioms Tails.expTwo
#print axioms Tails.expThree
#print axioms Tails.heightA
#print axioms Tails.heightB
#print axioms Tails.heightSpan
#print axioms Tails.expHalfOne
#print axioms Tails.logIndexUpper
#print axioms Tails.heightCountBox

-- Tails.HeightOrder
#print axioms Tails.heightCapacity
#print axioms Tails.stepAtZero
#print axioms Tails.heightUniform

-- Tails.Tails
#print axioms Tails.normEq
#print axioms Tails.normalize
#print axioms Tails.upperCount
#print axioms Tails.finiteFromCount
#print axioms Tails.Uniform.tail
#print axioms Tails.heightTail

-- Tails.Partial
#print axioms Tails.geometricBound
#print axioms Tails.deltaSum
#print axioms Tails.deltaBound
#print axioms Tails.truncateDelta
#print axioms Tails.partialSummation
#print axioms Tails.logShift
#print axioms Tails.logGrowth
#print axioms Tails.momentDecay

-- Tails.Exponential
#print axioms Tails.sumFromTail
#print axioms Tails.Uniform.moment
#print axioms Tails.heightMoment

-- Tails.Mestre
#print axioms Tails.trivialPrimeSum
#print axioms Tails.mestre

-- Tails.Local
#print axioms Tails.localFactorPos
#print axioms Tails.periodAPos
#print axioms Tails.periodBPos
#print axioms Tails.fractionNonneg
#print axioms Tails.densityNonneg
#print axioms Tails.residueDiff
#print axioms Tails.fractionCount

-- Tails.Strip
#print axioms Tails.widthPos
#print axioms Tails.shellEligible
#print axioms Tails.stripExcess
#print axioms Tails.stripDiscriminant
#print axioms Tails.stripLowerB
#print axioms Tails.signSum

-- Tails.Width
#print axioms Tails.sameA
#print axioms Tails.widthEq
#print axioms Tails.stripWidth
#print axioms Tails.widthProduct

-- Tails.Periods
#print axioms Tails.factorLarge
#print axioms Tails.factorPos
#print axioms Tails.factorLog
#print axioms Tails.periodARange
#print axioms Tails.periodBCast
#print axioms Tails.widthRatio
#print axioms Tails.modulusLog
#print axioms Tails.indexLower
#print axioms Tails.indexUpper
#print axioms Tails.periodCost

-- Tails.Blocks
#print axioms Tails.blockStep
#print axioms Tails.blockShift
#print axioms Tails.blocks
#print axioms Tails.windowSum
#print axioms Tails.windowPeriodic

-- Tails.Budget
#print axioms Tails.sideOne
#print axioms Tails.periodSide
#print axioms Tails.densityWindow
#print axioms Tails.rowCost
#print axioms Tails.rowConstantPos
#print axioms Tails.budget

-- Tails.Endpoints
#print axioms Tails.memActive
#print axioms Tails.densityWeighted
#print axioms Tails.mixedPos
#print axioms Tails.expConvexPair
#print axioms Tails.endpoints

-- Tails.StripEstimate
#print axioms Tails.stripEstimate

-- Tails.DyadicHeight
#print axioms Tails.dyadicPos
#print axioms Tails.dyadicLt
#print axioms Tails.dyadicMono
#print axioms Tails.splitCap
#print axioms Tails.dyadicHeight
#print axioms Tails.boundedHeightShell

-- Tails.Discard
#print axioms Tails.exceptionPowers
#print axioms Tails.discard
#print axioms Tails.bottomFiniteCost
#print axioms Tails.shellMixed

-- Tails.DyadicConductor
#print axioms Tails.mixedScaleEq
#print axioms Tails.sizeFloor
#print axioms Tails.contractPower
#print axioms Tails.mixedContract
#print axioms Tails.splitShell
#print axioms Tails.dyadicConductor

-- Tails.Absorb
#print axioms Tails.allCut
#print axioms Tails.absorb
#print axioms Tails.Uniform.lower
#print axioms Tails.uniformInterior
#print axioms Tails.conductorUniform

-- Tails.Conclusions
#print axioms Tails.conductorMixed
#print axioms Tails.conductorTail
#print axioms Tails.conductorMoment
#print axioms Tails.WeakBSD.transfer
#print axioms Tails.algebraicHeight
#print axioms Tails.algebraicConductor

-- Conventions
#print axioms Tails.Standard.primitive_iff
#print axioms Tails.Standard.height_cast
#print axioms Tails.Standard.conductor_data
#print axioms Tails.Standard.legendre_row
#print axioms Tails.Standard.prime_sum_eq
#print axioms Tails.Standard.formula_iff
#print axioms Tails.Standard.count_iff
#print axioms Tails.Standard.local_mean_eq
#print axioms Tails.Standard.term_nonneg
#print axioms Tails.Standard.density_iff
#print axioms Tails.Standard.quotient_exact
#print axioms Tails.Standard.period_iff
#print axioms Tails.Standard.local_iff
#print axioms Tails.Standard.exceptional_iff
#print axioms Tails.Standard.classes_eq
#print axioms Tails.Standard.standard_moment
#print axioms Tails.Standard.standard_tail
#print axioms Tails.Standard.by_height
#print axioms Tails.Standard.by_conductor
#print axioms Tails.Standard.rank_equality
#print axioms Tails.Standard.periodic_orthogonality
#print axioms Tails.Standard.legendre_period
#print axioms Tails.Standard.fejer_eq
#print axioms Tails.Standard.fejer_kernel
