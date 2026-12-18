@echo off
setlocal
cd /d "%~dp0"
if exist "..\tmp\leancheck\lean-4.24.0-windows\bin\lake.exe" set "PATH=%CD%\..\tmp\leancheck\lean-4.24.0-windows\bin;%PATH%"
rem Lake resolves the same dependencies and targets as the cross-platform build.
lake build
exit /b %ERRORLEVEL%
