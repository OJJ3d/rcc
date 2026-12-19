@echo off
wsl.exe -e sh -c "exec ~/work/rcc-headed/desktop/run arm64"
if errorlevel 1 pause
