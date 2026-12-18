@echo off
setlocal
cd /d "%~dp0"
if exist "..\tmp\leancheck\lean-4.24.0-windows\bin\lake.exe" set "PATH=%CD%\..\tmp\leancheck\lean-4.24.0-windows\bin;%PATH%"
if not exist ".lake\build\lib\lean" mkdir ".lake\build\lib\lean"
lake env lean -o .lake/build/lib/lean/NormalizedEnergy.olean lean/NormalizedEnergy.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ArithmeticGrowth.olean lean/ArithmeticGrowth.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeRefinement.olean lean/PrimeRefinement.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeCrossTerms.olean lean/PrimeCrossTerms.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeJoint.olean lean/PrimeJoint.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeCorrelation.olean lean/PrimeCorrelation.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeSingle.olean lean/PrimeSingle.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeScale.olean lean/PrimeScale.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean lean/PrimeLoss.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeShift.olean lean/PrimeShift.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaLean.olean lean/ZetaLean.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/GammaCells.olean lean/GammaCells.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeCycles.olean lean/PrimeCycles.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeFold.olean lean/PrimeFold.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeError.olean lean/PrimeError.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/FullPowers.olean lean/FullPowers.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PowerPairs.olean lean/PowerPairs.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/GammaMismatch.olean lean/GammaMismatch.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/AnalyticInputs.olean lean/AnalyticInputs.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaGrowth.olean lean/ZetaGrowth.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaZeros.olean lean/ZetaZeros.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaContour.olean lean/ZetaContour.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaLogDeriv.olean lean/ZetaLogDeriv.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaResidue.olean lean/ZetaResidue.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaExplicit.olean lean/ZetaExplicit.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaHigher.olean lean/ZetaHigher.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean lean/ZetaFinal.lean
exit /b %ERRORLEVEL%
