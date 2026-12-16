@echo off
setlocal
cd /d "%~dp0"
if exist "..\tmp\leancheck\lean-4.24.0-windows\bin\lake.exe" set "PATH=%CD%\..\tmp\leancheck\lean-4.24.0-windows\bin;%PATH%"
if not exist ".lake\build\lib\lean" mkdir ".lake\build\lib\lean"
lake env lean -o .lake/build/lib/lean/NormalizedEnergy.olean NormalizedEnergy.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ArithmeticGrowth.olean ArithmeticGrowth.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeRefinement.olean PrimeRefinement.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeCrossTerms.olean PrimeCrossTerms.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeJoint.olean PrimeJoint.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeCorrelation.olean PrimeCorrelation.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeSingle.olean PrimeSingle.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeScale.olean PrimeScale.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean PrimeLoss.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeShift.olean PrimeShift.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaLean.olean ZetaLean.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/GammaCells.olean GammaCells.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeCycles.olean PrimeCycles.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeFold.olean PrimeFold.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PrimeError.olean PrimeError.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/FullPowers.olean FullPowers.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/PowerPairs.olean PowerPairs.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/GammaMismatch.olean GammaMismatch.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/AnalyticInputs.olean AnalyticInputs.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaGrowth.olean ZetaGrowth.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaZeros.olean ZetaZeros.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaContour.olean ZetaContour.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaLogDeriv.olean ZetaLogDeriv.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaResidue.olean ZetaResidue.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaExplicit.olean ZetaExplicit.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean -o .lake/build/lib/lean/ZetaHigher.olean ZetaHigher.lean
if errorlevel 1 exit /b %ERRORLEVEL%
lake env lean ZetaFinal.lean
exit /b %ERRORLEVEL%
